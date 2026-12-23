/-
A braided category as the equivariantization of its de-equivariantization.
-/
import Canon.Lemmas.TensorCat.Gauging.FreeModule
import Canon.CategoryTheory.Monoidal.ModLinear
import Canon.TensorCat.Equivariantization.Monoidal

/-!
# Free modules as equivariant modules

Let `T` be a central functor from the representations of a finite group given by a braiding of
`D`.  A free module `A ⊗ X` is equivariant by the translations of `A`, and this gives a monoidal
functor from `D` to the equivariant modules.  When the average of the translations is the unit
of `A` composed with a counit `e`, and `A` splits by Galois points, this functor is an
equivalence: an equivariant module is free on the image of its averaging idempotent.

## Main definitions

* `TensorCat.Gauging.freeTranslate`: the translation of a free module.
* `TensorCat.Gauging.freeEquivariant`: the functor to the equivariant modules.
* `TensorCat.Gauging.freeEquivariantMonoidal`: its monoidal structure.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj

universe v₁ u₁ u

namespace TensorCat.Gauging

section Translate

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- A translation endomorphism is a morphism of monoids. -/
instance isMonHom_translationEnd (g : G) : IsMonHom (translationEnd T g) :=
  inferInstanceAs (IsMonHom (T.regularTranslation g⁻¹).hom)

/-- The translation by `g` after the one by `g⁻¹` is the identity. -/
@[reassoc]
theorem translationEnd_inv_comp (g : G) :
    translationEnd T g⁻¹ ≫ translationEnd T g = 𝟙 T.regularAlgebra.X := by
  rw [translationEnd_comp, inv_mul_cancel, translationEnd_one]

/-- The translation by `g⁻¹` after the one by `g` is the identity. -/
@[reassoc]
theorem translationEnd_comp_inv (g : G) :
    translationEnd T g ≫ translationEnd T g⁻¹ = 𝟙 T.regularAlgebra.X := by
  rw [translationEnd_comp, mul_inv_cancel, translationEnd_one]

/-- The translation of a free module by `g`, as a morphism of modules. -/
noncomputable def freeTranslateHom (g : G) (X : D) :
    (T.translationFunctor g).obj ((freeModule T).obj X) ⟶ (freeModule T).obj X :=
  Mod.Hom.mk' (translationEnd T g⁻¹ ▷ X) (by
    change (translationEnd T g ▷ (T.regularAlgebra.X ⊗ X) ≫
        (α_ T.regularAlgebra.X T.regularAlgebra.X X).inv ≫ μ[T.regularAlgebra.X] ▷ X) ≫
          translationEnd T g⁻¹ ▷ X =
      T.regularAlgebra.X ◁ (translationEnd T g⁻¹ ▷ X) ≫
        (α_ T.regularAlgebra.X T.regularAlgebra.X X).inv ≫ μ[T.regularAlgebra.X] ▷ X
    simp only [Category.assoc]
    rw [associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight,
      IsMonHom.mul_hom (translationEnd T g⁻¹), MonoidalCategory.tensorHom_def,
      Category.assoc, ← comp_whiskerRight_assoc, translationEnd_comp_inv,
      id_whiskerRight, Category.id_comp])

/-- The translations of free modules are invertible. -/
instance isIso_freeTranslateHom (g : G) (X : D) : IsIso (freeTranslateHom T g X) :=
  haveI : IsIso (freeTranslateHom T g X).hom :=
    (whiskerRightIso (C := D) ⟨translationEnd T g⁻¹, translationEnd T g,
      translationEnd_inv_comp T g, translationEnd_comp_inv T g⟩ X).isIso_hom
  isIso_of_isIso_hom _

/-- The translation of a free module by `g`. -/
noncomputable def freeTranslate (g : G) (X : D) :
    (T.translationFunctor g).obj ((freeModule T).obj X) ≅ (freeModule T).obj X :=
  asIso (freeTranslateHom T g X)

/-- The generating object is fixed by the translations. -/
theorem freeUnit_freeTranslate (g : G) (X : D) :
    freeUnit T.regularAlgebra.X X ≫ (freeTranslate T g X).hom.hom =
      freeUnit T.regularAlgebra.X X := by
  change ((λ_ X).inv ≫ η[T.regularAlgebra.X] ▷ X) ≫ translationEnd T g⁻¹ ▷ X =
    (λ_ X).inv ≫ η[T.regularAlgebra.X] ▷ X
  rw [Category.assoc, ← comp_whiskerRight, IsMonHom.one_hom]

/-- Morphisms out of a translated free module are equal when they agree on the generating
object. -/
theorem freeTranslate_hom_ext {g : G} {X : D} {M : Mod D T.regularAlgebra.X}
    {φ ψ : (T.translationFunctor g).obj ((freeModule T).obj X) ⟶ M}
    (h : freeUnit T.regularAlgebra.X X ≫ φ.hom = freeUnit T.regularAlgebra.X X ≫ ψ.hom) :
    φ = ψ := by
  have e : freeUnit T.regularAlgebra.X X ≫ (freeTranslate T g X).inv.hom =
      freeUnit T.regularAlgebra.X X :=
    (congrArg (· ≫ (freeTranslate T g X).inv.hom) (freeUnit_freeTranslate T g X)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (freeUnit T.regularAlgebra.X X ≫ ·)
        (congrArg Mod.Hom.hom (freeTranslate T g X).hom_inv_id :)).trans (Category.comp_id _)))
  rw [← cancel_epi (freeTranslate T g X).inv]
  refine free_hom_ext _ ?_
  change _ ≫ _ ≫ φ.hom = _ ≫ _ ≫ ψ.hom
  rw [← Category.assoc, ← Category.assoc]
  exact (congrArg (· ≫ φ.hom) e).trans (h.trans (congrArg (· ≫ ψ.hom) e).symm)

end Translate

section Equivariant

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- The free module on `X` as an equivariant module. -/
noncomputable def freeEquivariantObj (X : D) : Equivariant T.deEquivAction where
  obj := (freeModule T).obj X
  u g := freeTranslate T g X
  comm g h := by
    refine Mod.hom_ext _ _ ?_
    change translationEnd T h⁻¹ ▷ X ≫ translationEnd T g⁻¹ ▷ X =
      𝟙 (T.regularAlgebra.X ⊗ X) ≫ translationEnd T (g * h)⁻¹ ▷ X
    rw [Category.id_comp, ← comp_whiskerRight, translationEnd_comp, mul_inv_rev]

/-- The functor from `D` to the equivariant modules. -/
noncomputable def freeEquivariant : D ⥤ Equivariant T.deEquivAction where
  obj := freeEquivariantObj T
  map {X Y} f := ⟨(freeModule T).map f, fun g => Mod.hom_ext _ _ (by
    change T.regularAlgebra.X ◁ f ≫ translationEnd T g⁻¹ ▷ Y =
      translationEnd T g⁻¹ ▷ X ≫ T.regularAlgebra.X ◁ f
    exact whisker_exchange _ _)⟩
  map_id X := Equivariant.hom_ext ((freeModule T).map_id X)
  map_comp f g := Equivariant.hom_ext ((freeModule T).map_comp f g)

/-- The unit comparison of a translation, read through the unit of the relative tensor product. -/
theorem eps_eta_translation (g : G) :
    Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) ≫
        (Functor.OplaxMonoidal.η (T.deEquivAction.F g)).hom =
      Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) := by
  have h1 : Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) ≫
        (Functor.LaxMonoidal.ε (T.deEquivAction.F g)).hom =
      Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) :=
    (T.tensorCategory_spec.2.1 g).1
  have h2 := congrArg Mod.Hom.hom (Functor.Monoidal.εIso (T.deEquivAction.F g)).hom_inv_id
  exact (congrArg (· ≫ _) h1).symm.trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h2).trans (Category.comp_id _)))

/-- The tensor comparison of a translation, read through the projections. -/
theorem proj_delta_translation (g : G) (M N : Mod D T.regularAlgebra.X) :
    proj T M N ≫ (Functor.OplaxMonoidal.δ (T.deEquivAction.F g) M N).hom =
      proj T ((T.translationFunctor g).obj M) ((T.translationFunctor g).obj N) := by
  have h1 : proj T ((T.translationFunctor g).obj M) ((T.translationFunctor g).obj N) ≫
      (Functor.LaxMonoidal.μ (T.deEquivAction.F g) M N).hom = proj T M N :=
    (T.tensorCategory_spec.2.1 g).2 M N
  have h2 := congrArg Mod.Hom.hom (Functor.Monoidal.μIso (T.deEquivAction.F g) M N).hom_inv_id
  exact (congrArg (· ≫ _) h1).symm.trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h2).trans (Category.comp_id _)))

/-- The unit comparison of free modules commutes with the translations. -/
theorem isHom_freeEta :
    letI := freeModOplaxMonoidal T
    Equivariant.IsHom (freeEquivariantObj T (𝟙_ D)) (𝟙_ (Equivariant T.deEquivAction))
      (Functor.OplaxMonoidal.η (freeModule T)) := by
  let _ := freeModOplaxMonoidal T
  intro g
  refine freeTranslate_hom_ext T ?_
  have e : freeUnit T.regularAlgebra.X (𝟙_ D) ≫ (Functor.OplaxMonoidal.η (freeModule T)).hom =
      Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) := by
    change freeUnit T.regularAlgebra.X (𝟙_ D) ≫
      T.regularAlgebra.X ◁ Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) ≫
        T.regularAlgebra.X ◁ 𝟙 _ ≫ _ = _
    erw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact (freeHomEquiv T.regularAlgebra.X (𝟙_ D) _).apply_symm_apply _
  change freeUnit T.regularAlgebra.X (𝟙_ D) ≫ (Functor.OplaxMonoidal.η (freeModule T)).hom ≫
      (Functor.OplaxMonoidal.η (T.deEquivAction.F g)).hom =
    freeUnit T.regularAlgebra.X (𝟙_ D) ≫ (freeTranslate T g (𝟙_ D)).hom.hom ≫
      (Functor.OplaxMonoidal.η (freeModule T)).hom
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  rw [freeUnit_freeTranslate, e]
  exact eps_eta_translation T g

/-- The tensor comparison of free modules commutes with the translations. -/
theorem isHom_freeDelta (X Y : D) :
    letI := freeModOplaxMonoidal T
    Equivariant.IsHom (freeEquivariantObj T (X ⊗ Y))
      (freeEquivariantObj T X ⊗ freeEquivariantObj T Y)
      (Functor.OplaxMonoidal.δ (freeModule T) X Y) := by
  let _ := freeModOplaxMonoidal T
  intro g
  refine freeTranslate_hom_ext T ?_
  have e : freeUnit T.regularAlgebra.X (X ⊗ Y) ≫ (Functor.OplaxMonoidal.δ (freeModule T) X Y).hom =
      (freeUnit T.regularAlgebra.X X ⊗ₘ freeUnit T.regularAlgebra.X Y) ≫
        proj T ((freeModule T).obj X) ((freeModule T).obj Y) := by
    rw [freeModOplax_delta]; exact (freeHomEquiv _ _ _).apply_symm_apply _
  have hn : ((freeTranslate T g X).hom.hom ⊗ₘ (freeTranslate T g Y).hom.hom) ≫
      proj T ((freeModule T).obj X) ((freeModule T).obj Y) =
    proj T ((T.translationFunctor g).obj ((freeModule T).obj X))
      ((T.translationFunctor g).obj ((freeModule T).obj Y)) ≫
        ((freeTranslate T g X).hom ⊗ₘ (freeTranslate T g Y).hom).hom :=
    proj_naturality _ _
  change freeUnit T.regularAlgebra.X (X ⊗ Y) ≫ (Functor.OplaxMonoidal.δ (freeModule T) X Y).hom ≫
      (Functor.OplaxMonoidal.δ (T.deEquivAction.F g) ((freeModule T).obj X)
        ((freeModule T).obj Y)).hom ≫
        ((freeTranslate T g X).hom ⊗ₘ (freeTranslate T g Y).hom).hom =
    freeUnit T.regularAlgebra.X (X ⊗ Y) ≫ (freeTranslate T g (X ⊗ Y)).hom.hom ≫
      (Functor.OplaxMonoidal.δ (freeModule T) X Y).hom
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  rw [freeUnit_freeTranslate, e]
  refine (Category.assoc _ _ _).trans ?_
  erw [← Category.assoc (proj T _ _), proj_delta_translation, ← hn, ← Category.assoc,
    tensorHom_comp_tensorHom, freeUnit_freeTranslate, freeUnit_freeTranslate]

/-- The functor to the equivariant modules is oplax monoidal. -/
@[instance_reducible]
noncomputable def freeEquivariantOplax : (freeEquivariant T).OplaxMonoidal :=
  letI := freeModOplaxMonoidal T
  Functor.OplaxMonoidal.mk
    ⟨Functor.OplaxMonoidal.η (freeModule T), isHom_freeEta T⟩
    (fun X Y => ⟨Functor.OplaxMonoidal.δ (freeModule T) X Y, isHom_freeDelta T X Y⟩)
    (fun f X => Equivariant.hom_ext
      (Functor.OplaxMonoidal.δ_natural_left (F := freeModule T) f X))
    (fun X f => Equivariant.hom_ext
      (Functor.OplaxMonoidal.δ_natural_right (F := freeModule T) X f))
    (fun X Y Z => Equivariant.hom_ext
      (Functor.OplaxMonoidal.associativity (F := freeModule T) X Y Z))
    (fun X => Equivariant.hom_ext (Functor.OplaxMonoidal.left_unitality (F := freeModule T) X))
    (fun X => Equivariant.hom_ext (Functor.OplaxMonoidal.right_unitality (F := freeModule T) X))

/-- A morphism of equivariant objects is invertible when its underlying morphism is. -/
theorem isIso_of_isIso_val {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {H : Type u}
    [Group H] {act : GroupAction H C} {X Y : Equivariant act} (f : X ⟶ Y) [IsIso f.1] :
    IsIso f :=
  (Equivariant.isoMk (asIso f.1) f.2).isIso_hom

variable [BraidedCategory D] [IsCommMonObj T.regularAlgebra.X]
  (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X)

/-- The functor to the equivariant modules is monoidal. -/
@[instance_reducible]
noncomputable def freeEquivariantMonoidal : (freeEquivariant T).Monoidal :=
  letI := freeEquivariantOplax T
  letI := freeModOplaxMonoidal T
  haveI : IsIso (Functor.OplaxMonoidal.η (freeEquivariant T)) :=
    haveI : IsIso (Functor.OplaxMonoidal.η (freeEquivariant T)).1 :=
      isIso_freeModOplax_eta (T := T) T.tensorCategory_spec.1
    isIso_of_isIso_val _
  haveI : ∀ X Y, IsIso (Functor.OplaxMonoidal.δ (freeEquivariant T) X Y) := fun X Y =>
    haveI : IsIso (Functor.OplaxMonoidal.δ (freeEquivariant T) X Y).1 := by
      change IsIso (Functor.OplaxMonoidal.δ (freeModule T) X Y)
      rw [freeModOplax_delta]
      exact isIso_freeDelta hβ T.tensorCategory_spec.1 X Y
    isIso_of_isIso_val _
  (Functor.CoreMonoidal.ofOplaxMonoidal (freeEquivariant T)).toMonoidal

end Equivariant

section Averaging

attribute [local instance] CentralFunctor.tensorCategory

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  {T : CentralFunctor (Rep.FinDim k G) D}

/-- The structure isomorphism of an equivariant module, as an endomorphism in `D`. -/
noncomputable def underU (M : Equivariant T.deEquivAction) (g : G) : M.obj.X ⟶ M.obj.X :=
  (M.u g).hom.hom

/-- The endomorphisms of an equivariant module compose as the group. -/
@[reassoc]
theorem underU_comp (M : Equivariant T.deEquivAction) (g h : G) :
    underU M h ≫ underU M g = underU M (g * h) := by
  have e := congrArg Mod.Hom.hom (M.comm g h)
  change underU M h ≫ underU M g = 𝟙 M.obj.X ≫ underU M (g * h) at e
  rw [e, Category.id_comp]

/-- The endomorphisms of an equivariant module are invertible. -/
instance isIso_underU (M : Equivariant T.deEquivAction) (g : G) : IsIso (underU M g) :=
  inferInstanceAs (IsIso ((Mod.forget (D := D) T.regularAlgebra.X).map (M.u g).hom))

/-- The unit element acts on an equivariant module as the identity. -/
theorem underU_one (M : Equivariant T.deEquivAction) : underU M 1 = 𝟙 M.obj.X := by
  rw [← cancel_epi (underU M 1), underU_comp, _root_.mul_one, Category.comp_id]

/-- The endomorphisms of an equivariant module are semilinear. -/
theorem smul_underU (M : Equivariant T.deEquivAction) (g : G) :
    ModObj.smul (M := T.regularAlgebra.X) (X := M.obj.X) ≫ underU M g =
      translationEnd T g⁻¹ ▷ M.obj.X ≫ T.regularAlgebra.X ◁ underU M g ≫
        ModObj.smul (M := T.regularAlgebra.X) (X := M.obj.X) := by
  have e : (translationEnd T g ▷ M.obj.X ≫
      ModObj.smul (M := T.regularAlgebra.X) (X := M.obj.X)) ≫ underU M g =
        T.regularAlgebra.X ◁ underU M g ≫
          ModObj.smul (M := T.regularAlgebra.X) (X := M.obj.X) :=
    IsModHom.smul_hom (A := T.regularAlgebra.X) (f := (M.u g).hom.hom)
  rw [← e, ← Category.assoc, ← Category.assoc (translationEnd T g⁻¹ ▷ _),
    ← comp_whiskerRight, translationEnd_inv_comp, id_whiskerRight, Category.id_comp]

end Averaging

section Equivalence

attribute [local instance] CentralFunctor.tensorCategory

variable {k : Type u} [Field k] {G : Type u} [Group G] [Fintype G] [DecidableEq G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  [BraidedCategory D] [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  {T : CentralFunctor (Rep.FinDim k G) D}
  (S : GaloisSplitting (translationEnd T)) {e : T.regularAlgebra.X ⟶ 𝟙_ D}
  (he : η[T.regularAlgebra.X] ≫ e = 𝟙 (𝟙_ D))
  (havg : ∑ g : G, translationEnd T g = (Fintype.card G : k) • (e ≫ η[T.regularAlgebra.X]))
  (hG : (Fintype.card G : k) ≠ 0)

omit [DecidableEq G] [IsIdempotentComplete D] [BraidedCategory D] [Linear k D]
  [MonoidalLinear k D] [MonoidalPreadditive D] in
/-- The sum of the translations by the inverses is the sum of the translations. -/
theorem sum_translationEnd_inv :
    ∑ g : G, translationEnd T g⁻¹ = ∑ g : G, translationEnd T g :=
  Equiv.sum_comp (Equiv.inv G) (translationEnd T)

omit [DecidableEq G] [IsIdempotentComplete D] [BraidedCategory D]
  in
include havg hG in
/-- An invariant morphism to a free module takes its values in the generating object. -/
theorem eq_comp_freeUnit_of_invariant {X Y : D} (a : X ⟶ T.regularAlgebra.X ⊗ Y)
    (ha : ∀ g : G, a ≫ translationEnd T g⁻¹ ▷ Y = a) :
    a = (a ≫ e ▷ Y ≫ (λ_ Y).hom) ≫ (λ_ Y).inv ≫ η[T.regularAlgebra.X] ▷ Y := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight]
  refine smul_right_injective _ hG ?_
  change (Fintype.card G : k) • a = (Fintype.card G : k) • (a ≫ _)
  rw [← Linear.comp_smul, ← MonoidalLinear.smul_whiskerRight, ← havg,
    ← sum_translationEnd_inv, sum_whiskerRight, Preadditive.comp_sum,
    Finset.sum_congr rfl (fun g _ => ha g)]
  simp [Nat.cast_smul_eq_nsmul]

omit [DecidableEq G] [BraidedCategory D] in
include havg hG in
/-- The functor to the equivariant modules is full. -/
theorem full_freeEquivariant : (freeEquivariant T).Full := by
  refine ⟨fun {X Y} f => ?_⟩
  have hf : ∀ g : G, (freeUnit T.regularAlgebra.X X ≫ f.1.hom) ≫ translationEnd T g⁻¹ ▷ Y =
      freeUnit T.regularAlgebra.X X ≫ f.1.hom := fun g => by
    have e1 := congrArg (fun φ => freeUnit T.regularAlgebra.X X ≫ φ.hom) (f.2 g)
    change freeUnit T.regularAlgebra.X X ≫ f.1.hom ≫ translationEnd T g⁻¹ ▷ Y =
      freeUnit T.regularAlgebra.X X ≫ (freeTranslate T g X).hom.hom ≫ f.1.hom at e1
    exact (Category.assoc _ _ _).trans (e1.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f.1.hom) (freeUnit_freeTranslate T g X))))
  let a : X ⟶ T.regularAlgebra.X ⊗ Y := freeUnit T.regularAlgebra.X X ≫ f.1.hom
  refine ⟨a ≫ e ▷ Y ≫ (λ_ Y).hom, Equivariant.hom_ext (free_hom_ext _ ?_)⟩
  exact (freeUnit_naturality _ _).symm.trans
    (eq_comp_freeUnit_of_invariant havg hG a hf).symm

omit [Linear k D] [MonoidalLinear k D] [DecidableEq G] [Preadditive D] [MonoidalPreadditive D]
  [BraidedCategory D] in
include he in
/-- The functor to the equivariant modules is faithful. -/
theorem faithful_freeEquivariant : (freeEquivariant T).Faithful := by
  refine ⟨fun {X Y} f f' e1 => ?_⟩
  have e2 : T.regularAlgebra.X ◁ f = T.regularAlgebra.X ◁ f' :=
    congrArg (fun φ => φ.1.hom) e1
  have r : ∀ φ : X ⟶ Y, φ =
      (λ_ X).inv ≫ η[T.regularAlgebra.X] ▷ X ≫ T.regularAlgebra.X ◁ φ ≫ e ▷ Y ≫ (λ_ Y).hom := by
    intro φ
    rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, he]
    simp
  rw [r f, e2, ← r f']

/-- The averaging idempotent of an equivariant module. -/
noncomputable def averaging (M : Equivariant T.deEquivAction) : M.obj.X ⟶ M.obj.X :=
  (Fintype.card G : k)⁻¹ • ∑ g : G, underU M g

omit [DecidableEq G] [BraidedCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The averaging idempotent is invariant. -/
theorem averaging_underU (M : Equivariant T.deEquivAction) (h : G) :
    averaging M ≫ underU M h = averaging M := by
  rw [averaging, Linear.smul_comp, Preadditive.sum_comp]
  simp only [underU_comp]
  rw [← Equiv.sum_comp (Equiv.mulLeft h) (underU M)]
  rfl

omit [DecidableEq G] [BraidedCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] in
include hG in
/-- The averaging idempotent is idempotent. -/
theorem averaging_idem (M : Equivariant T.deEquivAction) :
    averaging M ≫ averaging M = averaging M := by
  conv_lhs => arg 2; rw [averaging]
  rw [Linear.comp_smul, Preadditive.comp_sum]
  simp only [averaging_underU, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hG, one_smul]

omit [IsIdempotentComplete D] [MonoidalLinear k D] [Linear k D] [MonoidalPreadditive D]
  in
include S in
/-- Contracting the point of the unit element with a translation. -/
theorem e_one_translationEnd_mul (g : G) :
    S.e 1 ≫ T.regularAlgebra.X ◁ translationEnd T g⁻¹ ≫ μ[T.regularAlgebra.X] =
      if g = 1 then η[T.regularAlgebra.X] else 0 := by
  rw [S.diag]
  exact if_congr ⟨fun h => inv_eq_one.1 h.symm, fun h => by rw [h, inv_one]⟩ rfl rfl

omit [IsIdempotentComplete D] in
include S havg in
/-- The point of the unit element contracted with the translations is the unit. -/
theorem sum_e_one_translationEnd :
    ∑ g : G, (λ_ T.regularAlgebra.X).inv ≫ S.e 1 ▷ T.regularAlgebra.X ≫
        (α_ _ _ _).hom ≫ T.regularAlgebra.X ◁ (μ[T.regularAlgebra.X] ≫ translationEnd T g⁻¹) =
      (ρ_ T.regularAlgebra.X).inv ≫ T.regularAlgebra.X ◁ η[T.regularAlgebra.X] := by
  have hm : ∀ g : G, ((λ_ T.regularAlgebra.X).inv ≫ S.e 1 ▷ T.regularAlgebra.X ≫ (α_ _ _ _).hom ≫
      T.regularAlgebra.X ◁ (μ[T.regularAlgebra.X] ≫ translationEnd T g⁻¹)) ≫
        μ[T.regularAlgebra.X] = if g = 1 then 𝟙 T.regularAlgebra.X else 0 := fun g => by
    calc
      _ = (λ_ T.regularAlgebra.X).inv ≫
          (S.e 1 ≫ T.regularAlgebra.X ◁ translationEnd T g⁻¹) ▷ T.regularAlgebra.X ≫
          ((T.regularAlgebra.X ⊗ T.regularAlgebra.X) ◁ translationEnd T g⁻¹ ≫
            μ[T.regularAlgebra.X] ▷ T.regularAlgebra.X) ≫ μ[T.regularAlgebra.X] := by
        rw [IsMonHom.mul_hom (translationEnd T g⁻¹), MonoidalCategory.tensorHom_def]
        simp
      _ = translationEnd T g⁻¹ ≫ (λ_ T.regularAlgebra.X).inv ≫
          (S.e 1 ≫ T.regularAlgebra.X ◁ translationEnd T g⁻¹ ≫ μ[T.regularAlgebra.X]) ▷
            T.regularAlgebra.X ≫ μ[T.regularAlgebra.X] := by
        rw [whisker_exchange, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
        simp
      _ = _ := by
        rw [e_one_translationEnd_mul S]
        split_ifs with hg
        · subst hg
          rw [inv_one, translationEnd_one, Category.id_comp, MonObj.one_mul, Iso.inv_hom_id]
        · simp
  let z : T.regularAlgebra.X ⟶ T.regularAlgebra.X ⊗ 𝟙_ D := (Fintype.card G : k) •
    ((λ_ T.regularAlgebra.X).inv ≫ S.e 1 ▷ T.regularAlgebra.X ≫ (α_ _ _ _).hom ≫
      T.regularAlgebra.X ◁ (μ[T.regularAlgebra.X] ≫ e))
  have hz : ∑ g : G, (λ_ T.regularAlgebra.X).inv ≫ S.e 1 ▷ T.regularAlgebra.X ≫ (α_ _ _ _).hom ≫
      T.regularAlgebra.X ◁ (μ[T.regularAlgebra.X] ≫ translationEnd T g⁻¹) =
        z ≫ T.regularAlgebra.X ◁ η[T.regularAlgebra.X] := by
    simp only [z, ← Preadditive.comp_sum, ← whiskerLeft_sum, sum_translationEnd_inv, havg]
    simp
  have h1 : z ≫ (ρ_ T.regularAlgebra.X).hom = 𝟙 T.regularAlgebra.X := by
    have := congrArg (· ≫ μ[T.regularAlgebra.X]) hz
    simp only [Preadditive.sum_comp, hm, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Category.assoc, MonObj.mul_one] at this
    exact this.symm
  rw [hz, Iso.comp_hom_eq_id] at *
  · rw [h1]

include S havg hG in
/-- Every equivariant module is free on the image of its averaging idempotent. -/
theorem essSurj_freeEquivariant : (freeEquivariant T).EssSurj := by
  refine ⟨fun M => ?_⟩
  obtain ⟨Y, i, p, hip, hpi⟩ :=
    IsIdempotentComplete.idempotents_split M.obj.X (averaging M) (averaging_idem hG M)
  have hiv : ∀ g, i ≫ underU M g = i := fun g => by
    have e1 : i ≫ averaging M = i := by rw [← hpi, reassoc_of% hip]
    conv_lhs => rw [← e1, Category.assoc, averaging_underU, e1]
  have hP : (Fintype.card G : k) • (p ≫ i) = ∑ g : G, underU M g := by
    rw [hpi, averaging, smul_smul, mul_inv_cancel₀ hG, one_smul]
  let c : T.regularAlgebra.X ⊗ M.obj.X ⟶ M.obj.X :=
    ModObj.smul (M := T.regularAlgebra.X) (X := M.obj.X)
  have hc : T.regularAlgebra.X ◁ c ≫ c =
      (α_ T.regularAlgebra.X T.regularAlgebra.X M.obj.X).inv ≫
        μ[T.regularAlgebra.X] ▷ M.obj.X ≫ c :=
    ModObj.mul_smul_self_flip (M := T.regularAlgebra.X) M.obj.X
  let φ : T.regularAlgebra.X ⊗ Y ⟶ M.obj.X := T.regularAlgebra.X ◁ i ≫ c
  let ψ : M.obj.X ⟶ T.regularAlgebra.X ⊗ Y := (Fintype.card G : k) •
    ((λ_ _).inv ≫ S.e 1 ▷ M.obj.X ≫ (α_ _ _ _).hom ≫ T.regularAlgebra.X ◁ (c ≫ p))
  have hcv : ∀ g, c ≫ underU M g =
      translationEnd T g⁻¹ ▷ M.obj.X ≫ T.regularAlgebra.X ◁ underU M g ≫ c :=
    smul_underU M
  have hψφ : ψ ≫ φ = 𝟙 M.obj.X := by
    calc
      ψ ≫ φ = ∑ g : G, (λ_ _).inv ≫ S.e 1 ▷ M.obj.X ≫ (α_ _ _ _).hom ≫
          T.regularAlgebra.X ◁ (c ≫ underU M g) ≫ c := by
        simp [ψ, φ, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← whiskerLeft_sum, ← hP]
      _ = ∑ g : G, underU M g ≫ (λ_ _).inv ≫
          (S.e 1 ≫ T.regularAlgebra.X ◁ translationEnd T g⁻¹ ≫ μ[T.regularAlgebra.X]) ▷
            M.obj.X ≫ c := by
        refine Finset.sum_congr rfl fun g _ => ?_
        simp only [hcv, MonoidalCategory.whiskerLeft_comp, Category.assoc, hc]
        rw [← associator_naturality_middle_assoc, ← associator_naturality_right_assoc,
          Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, whisker_exchange_assoc,
          leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
          Category.assoc]
      _ = 𝟙 _ := by
        simp only [e_one_translationEnd_mul S]
        rw [Finset.sum_eq_single_of_mem (1 : G) (Finset.mem_univ _)
          (fun g _ hg => by simp [hg]), if_pos rfl, underU_one, Category.id_comp]
        simp [c]
  have hφv : ∀ g, φ ≫ underU M g = translationEnd T g⁻¹ ▷ Y ≫ φ := fun g => by
    simp only [φ, Category.assoc, hcv, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hiv]
  have hcφ : T.regularAlgebra.X ◁ φ ≫ c =
      (α_ T.regularAlgebra.X T.regularAlgebra.X Y).inv ≫ μ[T.regularAlgebra.X] ▷ Y ≫ φ := by
    simp only [φ, MonoidalCategory.whiskerLeft_comp, Category.assoc, hc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  have hφψ : φ ≫ ψ = 𝟙 (T.regularAlgebra.X ⊗ Y) := by
    have : IsSplitMono (T.regularAlgebra.X ◁ i) := ⟨⟨T.regularAlgebra.X ◁ p, by
      rw [← MonoidalCategory.whiskerLeft_comp, hip, MonoidalCategory.whiskerLeft_id]⟩⟩
    rw [← cancel_mono (T.regularAlgebra.X ◁ i), Category.id_comp]
    calc
      (φ ≫ ψ) ≫ T.regularAlgebra.X ◁ i =
        ∑ g : G, φ ≫ (λ_ _).inv ≫ S.e 1 ▷ M.obj.X ≫ (α_ _ _ _).hom ≫
          T.regularAlgebra.X ◁ (c ≫ underU M g) := by
        simp [ψ, ← Preadditive.comp_sum, ← whiskerLeft_sum, ← hP]
      _ = ∑ g : G, ((λ_ T.regularAlgebra.X).inv ≫ S.e 1 ▷ T.regularAlgebra.X ≫ (α_ _ _ _).hom ≫
          T.regularAlgebra.X ◁ (μ[T.regularAlgebra.X] ≫ translationEnd T g⁻¹)) ▷ Y ≫
            (α_ _ _ _).hom ≫ T.regularAlgebra.X ◁ φ := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
          associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
          reassoc_of% hcφ, hφv]
        monoidal
      _ = T.regularAlgebra.X ◁ i := by
        rw [← Preadditive.sum_comp, ← sum_whiskerRight, sum_e_one_translationEnd S havg]
        calc
          _ = T.regularAlgebra.X ◁
              ((λ_ Y).inv ≫ (η[T.regularAlgebra.X] ▷ Y ≫ T.regularAlgebra.X ◁ i) ≫ c) := by
            simp only [φ]
            monoidal
          _ = _ := by
            rw [← whisker_exchange, Category.assoc]
            simp [c]
  let f : (freeEquivariant T).obj Y ⟶ M :=
    ⟨(freeHomEquiv _ Y M.obj).symm i, fun g => freeTranslate_hom_ext T (by
      change freeUnit _ Y ≫ φ ≫ underU M g = freeUnit _ Y ≫ _ ≫ φ
      have r : freeUnit T.regularAlgebra.X Y ≫ φ = i :=
        (freeHomEquiv T.regularAlgebra.X Y M.obj).apply_symm_apply i
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ underU M g) r).trans
        ((hiv g).trans (r.symm.trans ((congrArg (· ≫ φ) (freeUnit_freeTranslate T g Y)).symm.trans
          (Category.assoc _ _ _))))))⟩
  have : IsIso f.1.hom := ⟨⟨ψ, hφψ, hψφ⟩⟩
  have : IsIso f.1 := isIso_of_isIso_hom _
  have := isIso_of_isIso_val f
  exact ⟨Y, ⟨asIso f⟩⟩

omit [DecidableEq G] [BraidedCategory D] [Linear k D]
  [MonoidalLinear k D] in
/-- The functor to the equivariant modules is additive. -/
theorem additive_freeEquivariant [∀ g, (T.deEquivAction.F g).Additive] :
    (freeEquivariant T).Additive :=
  ⟨fun {_ _ f f'} => Equivariant.hom_ext (Mod.hom_ext _ _
    (MonoidalPreadditive.whiskerLeft_add (X := T.regularAlgebra.X) f f'))⟩

omit [DecidableEq G] [BraidedCategory D] in
/-- The functor to the equivariant modules is linear. -/
theorem linear_freeEquivariant [∀ g, (T.deEquivAction.F g).Additive]
    [∀ g, (T.deEquivAction.F g).Linear k] : (freeEquivariant T).Linear k :=
  ⟨fun {_ _} f r => Equivariant.hom_ext (Mod.hom_ext _ _
    (MonoidalLinear.whiskerLeft_smul (X := T.regularAlgebra.X) r f))⟩

include S he havg hG in
/-- The functor to the equivariant modules is an equivalence. -/
theorem isEquivalence_freeEquivariant : (freeEquivariant T).IsEquivalence :=
  have := full_freeEquivariant havg hG
  have := faithful_freeEquivariant (T := T) he
  have := essSurj_freeEquivariant S havg hG
  { }

end Equivalence

end TensorCat.Gauging
