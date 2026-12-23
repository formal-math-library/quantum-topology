/-
The induced-module equivalence and the translations.
-/
import Canon.Lemmas.TensorCat.Gauging.Recovery.InducedMonoidal

/-!
# The action and the translations

Let `A` be the regular algebra in an equivariantization of `C`.  The induced module of `T_g X` is
the induced module of `X` translated by `g`, the summand of `x` going to the summand of `x * g`
through the composition isomorphism of the action; these isomorphisms are natural and compatible
with the composition isomorphisms and with the monoidal structures.

## Main definitions

* `TensorCat.Gauging.RegularPoints.indTranslationIso`: the natural isomorphism for `g`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u w

namespace TensorCat.Gauging

variable {k : Type w} [Field k] {G : Type w} [Group G] [Fintype G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  {a : GroupAction G C} {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}

namespace RegularPoints

open Equivariant (indFamily indHom indMulHom)

variable (P : RegularPoints T)

omit [MonoidalPreadditive C] in
/-- A point acts on a translated module as its right translate acts on the module. -/
theorem pointAct_translationFunctor (g : G) (M : Mod (Equivariant a) T.regularAlgebra.X) (x : G) :
    P.pointAct ((T.translationFunctor g).obj M) x = P.pointAct M (x * g) := by
  change (λ_ M.X.obj).inv ≫ P.point x ▷ M.X.obj ≫
      (T.regularTranslation g⁻¹).hom.1 ▷ M.X.obj ≫ act M = _
  rw [← comp_whiskerRight_assoc, P.point_translation, inv_inv]
  rfl

variable [HasFiniteBiproducts C] [∀ g, (a.F g).Additive]

/-- The summand of `x` of the induced object of `T_g X` goes to the summand of `x * g` of that
of `X`. -/
noncomputable def translationHom (g : G) (X : C) :
    ⨁ indFamily a ((a.F g).obj X) ⟶ ⨁ indFamily a X :=
  ∑ x, biproduct.π (indFamily a ((a.F g).obj X)) x ≫ (a.γ x g).hom.app X ≫
    biproduct.ι (indFamily a X) (x * g)

/-- The inverse of `TensorCat.Gauging.RegularPoints.translationHom`. -/
noncomputable def translationInv (g : G) (X : C) :
    ⨁ indFamily a X ⟶ ⨁ indFamily a ((a.F g).obj X) :=
  ∑ x, biproduct.π (indFamily a X) (x * g) ≫ (a.γ x g).inv.app X ≫
    biproduct.ι (indFamily a ((a.F g).obj X)) x

omit [MonoidalPreadditive C] [∀ g, (a.F g).Additive] [DecidableEq G] in
/-- The comparison on a summand. -/
@[reassoc]
theorem ι_translationHom (g : G) (X : C) (x : G) :
    biproduct.ι (indFamily a ((a.F g).obj X)) x ≫ translationHom g X =
      (a.γ x g).hom.app X ≫ biproduct.ι (indFamily a X) (x * g) := by
  unfold translationHom
  rw [Preadditive.comp_sum, Finset.sum_eq_single x]
  · rw [biproduct.ι_π_self_assoc]
  · intro y _ hy
    rw [biproduct.ι_π_ne_assoc _ (Ne.symm hy), zero_comp]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

omit [MonoidalPreadditive C] [∀ g, (a.F g).Additive] [DecidableEq G] in
/-- The inverse comparison on a summand. -/
@[reassoc]
theorem ι_translationInv (g : G) (X : C) (x : G) :
    biproduct.ι (indFamily a X) (x * g) ≫ translationInv g X =
      (a.γ x g).inv.app X ≫ biproduct.ι (indFamily a ((a.F g).obj X)) x := by
  unfold translationInv
  rw [Preadditive.comp_sum, Finset.sum_eq_single x]
  · rw [biproduct.ι_π_self_assoc]
  · intro y _ hy
    rw [biproduct.ι_π_ne_assoc _ fun e => hy (mul_right_cancel e).symm, zero_comp]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

omit [MonoidalPreadditive C] [∀ g, (a.F g).Additive] in
/-- The comparison followed by a projection. -/
@[reassoc]
theorem translationHom_π (g : G) (X : C) (x : G) :
    translationHom g X ≫ biproduct.π (indFamily a X) (x * g) =
      biproduct.π (indFamily a ((a.F g).obj X)) x ≫ (a.γ x g).hom.app X := by
  refine biproduct.hom_ext' _ _ fun y => ?_
  rw [ι_translationHom_assoc]
  by_cases hy : y = x
  · subst hy
    rw [biproduct.ι_π_self, biproduct.ι_π_self_assoc, Category.comp_id]
  · rw [biproduct.ι_π_ne _ fun e => hy (mul_right_cancel e), biproduct.ι_π_ne_assoc _ hy,
      comp_zero, zero_comp]

omit [MonoidalPreadditive C] [∀ g, (a.F g).Additive] [DecidableEq G] in
/-- The inverse comparison followed by a projection. -/
@[reassoc]
theorem translationInv_π (g : G) (X : C) (x : G) :
    translationInv g X ≫ biproduct.π (indFamily a ((a.F g).obj X)) x =
      biproduct.π (indFamily a X) (x * g) ≫ (a.γ x g).inv.app X := by
  unfold translationInv
  rw [Preadditive.sum_comp, Finset.sum_eq_single x]
  · simp only [Category.assoc, biproduct.ι_π_self]
    exact congrArg (biproduct.π (indFamily a X) (x * g) ≫ ·) (Category.comp_id _)
  · intro y _ hy
    simp only [Category.assoc, biproduct.ι_π_ne _ hy, comp_zero]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

omit [MonoidalPreadditive C] [∀ g, (a.F g).Additive] [DecidableEq G] in
/-- The comparisons are inverse to each other. -/
theorem translationHom_translationInv (g : G) (X : C) :
    translationHom g X ≫ translationInv g X = 𝟙 (⨁ indFamily a ((a.F g).obj X)) ∧
      translationInv g X ≫ translationHom g X = 𝟙 (⨁ indFamily a X) := by
  constructor
  · refine biproduct.hom_ext' _ _ fun x => ?_
    rw [ι_translationHom_assoc, ι_translationInv, Iso.hom_inv_id_app_assoc, Category.comp_id]
  · refine biproduct.hom_ext' _ _ fun y => ?_
    obtain ⟨x, rfl⟩ : ∃ x, y = x * g := ⟨y * g⁻¹, by simp⟩
    rw [ι_translationInv_assoc, ι_translationHom, Iso.inv_hom_id_app_assoc, Category.comp_id]

omit [MonoidalPreadditive C] [DecidableEq G] in
/-- The comparison is a morphism of equivariant objects. -/
theorem isHom_translationHom (g : G) (X : C) :
    Equivariant.IsHom (Equivariant.ind a ((a.F g).obj X)) (Equivariant.ind a X)
      (translationHom g X) := fun h => by
  change (a.F h).map (translationHom g X) ≫ indHom a X h =
    indHom a ((a.F g).obj X) h ≫ translationHom g X
  refine Equivariant.map_biproduct_hom_ext (a.F h) (indFamily a ((a.F g).obj X)) fun x => ?_
  rw [← Functor.map_comp_assoc, ι_translationHom, Functor.map_comp, Category.assoc,
    Equivariant.map_ι_indHom, Equivariant.map_ι_indHom_assoc, ι_translationHom,
    reassoc_of% a.assoc h x g X]
  exact (congrArg (fun t => (a.F h).map ((a.γ x g).hom.app X) ≫
    (a.γ h (x * g)).hom.app X ≫ t)
    (biproduct.eqToHom_comp_ι (indFamily a X) (mul_assoc h x g).symm)).symm

/-- The comparisons are morphisms of modules. -/
theorem translationHom_pointAct (g : G) (X : C) (x : G) :
    P.pointAct (P.indModule ((a.F g).obj X)) x ≫ translationHom g X =
        translationHom g X ≫ P.pointAct ((T.translationFunctor g).obj (P.indModule X)) x ∧
      P.pointAct ((T.translationFunctor g).obj (P.indModule X)) x ≫ translationInv g X =
        translationInv g X ≫ P.pointAct (P.indModule ((a.F g).obj X)) x := by
  rw [P.pointAct_translationFunctor, P.pointAct_indModule, P.pointAct_indModule]
  have h1 : translationHom g X ≫ biproduct.π (indFamily a X) (x * g) ≫
      biproduct.ι (indFamily a X) (x * g) =
        (biproduct.π (indFamily a ((a.F g).obj X)) x ≫ biproduct.ι _ x) ≫ translationHom g X := by
    rw [translationHom_π_assoc, Category.assoc, ι_translationHom]
  refine ⟨h1.symm, ?_⟩
  change (biproduct.π (indFamily a X) (x * g) ≫ biproduct.ι (indFamily a X) (x * g)) ≫
      translationInv g X =
    translationInv g X ≫ biproduct.π (indFamily a ((a.F g).obj X)) x ≫ biproduct.ι _ x
  rw [Category.assoc, ι_translationInv, translationInv_π_assoc]

/-- The induced module of `T_g X` is the induced module of `X` translated by `g`. -/
noncomputable def translationObjIso (g : G) (X : C) :
    P.indModule ((a.F g).obj X) ≅ (T.translationFunctor g).obj (P.indModule X) :=
  let e₀ : Equivariant.ind a ((a.F g).obj X) ≅ Equivariant.ind a X := Equivariant.isoMk
    { hom := translationHom g X
      inv := translationInv g X
      hom_inv_id := (translationHom_translationInv g X).1
      inv_hom_id := (translationHom_translationInv g X).2 } (isHom_translationHom g X)
  { hom := Mod.Hom.mk' (M := P.indModule ((a.F g).obj X))
      (N := (T.translationFunctor g).obj (P.indModule X)) e₀.hom
      (P.smul_comp_of_pointAct (M := P.indModule ((a.F g).obj X))
        (N := (T.translationFunctor g).obj (P.indModule X)) e₀.hom
        fun x => (P.translationHom_pointAct g X x).1)
    inv := Mod.Hom.mk' (M := (T.translationFunctor g).obj (P.indModule X))
      (N := P.indModule ((a.F g).obj X)) e₀.inv
      (P.smul_comp_of_pointAct (M := (T.translationFunctor g).obj (P.indModule X))
        (N := P.indModule ((a.F g).obj X)) e₀.inv fun x => (P.translationHom_pointAct g X x).2)
    hom_inv_id := Mod.hom_ext _ _ e₀.hom_inv_id
    inv_hom_id := Mod.hom_ext _ _ e₀.inv_hom_id }

/-- The comparison of the action with the translations, natural in the object. -/
noncomputable def indTranslationIso (g : G) :
    a.F g ⋙ P.indModuleFunctor ≅ P.indModuleFunctor ⋙ T.translationFunctor g :=
  NatIso.ofComponents (P.translationObjIso g) fun {X Y} f => by
    refine Mod.hom_ext _ _ (Equivariant.hom_ext ?_)
    change (biproduct.map fun x => (a.F x).map ((a.F g).map f)) ≫ translationHom g Y =
      translationHom g X ≫ biproduct.map fun x => (a.F x).map f
    refine biproduct.hom_ext' _ _ fun x => ?_
    have h1 := (a.γ x g).hom.naturality f
    simp only [Functor.comp_map] at h1
    rw [biproduct.ι_map_assoc, ι_translationHom, ι_translationHom_assoc, biproduct.ι_map,
      reassoc_of% h1]

/-- The comparisons are compatible with the composition isomorphisms. -/
theorem indTranslationIso_comp (g h : G) (X : C) :
    (P.indTranslationIso g).hom.app ((a.F h).obj X) ≫
        (T.translationFunctor g).map ((P.indTranslationIso h).hom.app X) ≫
          (T.translationComp g h).hom.app (P.indModuleFunctor.obj X) =
      P.indModuleFunctor.map ((a.γ g h).hom.app X) ≫
        (P.indTranslationIso (g * h)).hom.app X := by
  refine Mod.hom_ext _ _ (Equivariant.hom_ext ?_)
  change translationHom g ((a.F h).obj X) ≫ translationHom h X ≫ 𝟙 (⨁ indFamily a X) =
    (biproduct.map fun x => (a.F x).map ((a.γ g h).hom.app X)) ≫ translationHom (g * h) X
  refine biproduct.hom_ext' _ _ fun x => ?_
  rw [Category.comp_id, ι_translationHom_assoc, ι_translationHom, biproduct.ι_map_assoc,
    ι_translationHom, reassoc_of% a.assoc x g h X]
  exact congrArg (fun t => (a.F x).map ((a.γ g h).hom.app X) ≫
    (a.γ x (g * h)).hom.app X ≫ t)
    (biproduct.eqToHom_comp_ι (indFamily a X) (mul_assoc x g h).symm)

omit [MonoidalPreadditive C] [∀ g, (a.F g).Additive] in
/-- The comparisons and the projection onto the diagonal summands. -/
theorem translationHom_indMulHom (g : G) (X Y : C) :
    indMulHom a ((a.F g).obj X) ((a.F g).obj Y) ≫
        (biproduct.map fun x => (a.F x).map (μ (a.F g) X Y)) ≫ translationHom g (X ⊗ Y) =
      (translationHom g X ⊗ₘ translationHom g Y) ≫ indMulHom a X Y := by
  refine biproduct.hom_ext _ _ fun y => ?_
  obtain ⟨x, rfl⟩ : ∃ x, y = x * g := ⟨y * g⁻¹, by simp⟩
  simp only [Category.assoc, translationHom_π, biproduct.map_π_assoc, Equivariant.indMulHom_π,
    Equivariant.indMulHom_π_assoc, tensorHom_comp_tensorHom_assoc, a.μ_comp_γ_app]

omit [MonoidalPreadditive C] [∀ g, (a.F g).Additive] in
/-- The comparisons and the unit comparison of the induction functor. -/
theorem indUnitHom_translationHom (g : G) :
    Equivariant.indUnitHom a ≫ (biproduct.map fun x => (a.F x).map (ε (a.F g))) ≫
        translationHom g (𝟙_ C) = Equivariant.indUnitHom a := by
  refine biproduct.hom_ext _ _ fun y => ?_
  obtain ⟨x, rfl⟩ : ∃ x, y = x * g := ⟨y * g⁻¹, by simp⟩
  simp only [Category.assoc, translationHom_π, biproduct.map_π_assoc]
  rw [reassoc_of% Equivariant.indUnitHom_π a x, Equivariant.indUnitHom_π a (x * g),
    a.map_ε_comp_γ_app, ← Category.assoc, Functor.Monoidal.ε_η, Category.id_comp]

end RegularPoints

end TensorCat.Gauging
