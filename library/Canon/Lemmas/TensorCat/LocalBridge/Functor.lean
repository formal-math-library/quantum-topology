/-
Local modules over a separable algebra as retracts of free modules.
-/
import Canon.Lemmas.TensorCat.FreeMod.Fusion
import Canon.TensorCat.LocalModule
import Canon.TensorCat.SeparableAlgebra

/-!
# Modules over a separable algebra as retracts of free modules

Let `A` be a separable algebra of a braided monoidal category `C`, with a section `s` of its
multiplication that is a morphism of bimodules.  For a right `A`-module `M` the action
`M ⊗ A ⟶ M` has the section `m ↦ m s₁ ⊗ s₂`, a morphism of modules; so `M` is the retract of
the free module `M ⊗ A` cut out by an idempotent, which in the category
`TensorCat.FreeMod A` of free modules is a morphism `M ⟶ M ⊗ A` of `C`.  This makes the
modules over `A` a full subcategory of the category `TensorCat.ProjMod A` of retracts of free
modules.  The constructions are made for the local modules `TensorCat.LocalMod A`; locality is
not used in this file.

## Main definitions

* `TensorCat.LocalMod.sec hA M`: the section `M ⟶ M ⊗ A` of the action of `A` on `M`.
* `TensorCat.LocalMod.toProjMod hA`: the functor from the local `A`-modules to the retracts of
  free `A`-modules; it sends `M` to the free module on `M` with the idempotent `sec hA M` and a
  morphism `f` of modules to `f ≫ sec hA N`.
* `TensorCat.LocalMod.ev hA φ`: for a morphism `φ` from a retract `U` of a free module to the
  image of a module `N`, the morphism of `C` from the generating object of `U` to `N`, and
  `TensorCat.LocalMod.lift hA g hg`, the morphism to the image of `N` with a given `ev`.

## Main results

* `TensorCat.LocalMod.sec_act`, `TensorCat.LocalMod.act_sec`: the section is a section, and it
  is a morphism of modules.
* `TensorCat.LocalMod.toProjMod_hom_ext`, `TensorCat.LocalMod.ev_comp`,
  `TensorCat.LocalMod.ev_comp_map`: morphisms with values in the image of a module are
  determined by their `ev`, which is computed in `C`.
* `TensorCat.LocalMod.toProjMod_full`, `TensorCat.LocalMod.toProjMod_faithful`: the functor is
  full and faithful; it is additive and linear.
-/

universe w v u

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace IsSeparableAlgebra

variable {A : C} [MonObj A]

/-- The image of the unit under a bimodule section of the multiplication absorbs a factor `A`
multiplied on the left as it does one multiplied on the right: multiplied on the left it is
the section. -/
theorem unit_section_mul_left (hA : IsSeparableAlgebra A) :
    (ρ_ A).inv ≫ A ◁ (η[A] ≫ hA.choose) ≫ (α_ A A A).inv ≫ μ[A] ▷ A = hA.choose := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hA.choose_spec.2.1, MonObj.mul_one_assoc,
    Iso.inv_hom_id_assoc]

/-- The image of the unit under a bimodule section of the multiplication, multiplied on the
right, is the section. -/
theorem unit_section_mul_right (hA : IsSeparableAlgebra A) :
    (λ_ A).inv ≫ (η[A] ≫ hA.choose) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = hA.choose := by
  rw [comp_whiskerRight, Category.assoc, hA.choose_spec.2.2, MonObj.one_mul_assoc,
    Iso.inv_hom_id_assoc]

end IsSeparableAlgebra

namespace LocalMod

variable [BraidedCategory C] {A : C} [MonObj A]

/-- The section of the action of a separable algebra `A` on a module `M`: the morphism
`M ⟶ M ⊗ A`, `m ↦ m s₁ ⊗ s₂`, where `s₁ ⊗ s₂` is the image of the unit of `A` under a
bimodule section of the multiplication. -/
noncomputable def sec (hA : IsSeparableAlgebra A) (M : LocalMod A) : M.X ⟶ M.X ⊗ A :=
  (ρ_ M.X).inv ≫ M.X ◁ (η[A] ≫ hA.choose) ≫ (α_ M.X A A).inv ≫ M.act ▷ A

/-- The section of the action followed by the action is the identity. -/
@[reassoc (attr := simp)]
theorem sec_act (hA : IsSeparableAlgebra A) (M : LocalMod A) : sec hA M ≫ M.act = 𝟙 M.X := by
  have h : sec hA M ≫ M.act =
      (ρ_ M.X).inv ≫ M.X ◁ (η[A] ≫ hA.choose ≫ μ[A]) ≫ M.act := by
    simp only [sec, Category.assoc, MonoidalCategory.whiskerLeft_comp, M.act_mul]
  rw [h, hA.choose_spec.1, Category.comp_id, M.act_one, Iso.inv_hom_id]

/-- The action followed by its section is the bimodule section of the multiplication followed
by the action on the first factor. -/
theorem act_sec_eq (hA : IsSeparableAlgebra A) (M : LocalMod A) :
    M.act ≫ sec hA M = M.X ◁ hA.choose ≫ (α_ M.X A A).inv ≫ M.act ▷ A := by
  have h1 : M.act ≫ sec hA M = (ρ_ (M.X ⊗ A)).inv ≫ (M.X ⊗ A) ◁ (η[A] ≫ hA.choose) ≫
      (α_ (M.X ⊗ A) A A).inv ≫ (M.act ▷ A ≫ M.act) ▷ A := by
    simp only [sec, comp_whiskerRight]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc]
  have h2 : M.act ▷ A ≫ M.act = (α_ M.X A A).hom ≫ M.X ◁ μ[A] ≫ M.act := by
    rw [M.act_mul, Iso.hom_inv_id_assoc]
  have h3 : (ρ_ (M.X ⊗ A)).inv ≫ (M.X ⊗ A) ◁ (η[A] ≫ hA.choose) ≫
      (α_ (M.X ⊗ A) A A).inv ≫ ((α_ M.X A A).hom ≫ M.X ◁ μ[A] ≫ M.act) ▷ A =
      M.X ◁ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ hA.choose) ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫
        (α_ M.X A A).inv ≫ M.act ▷ A := by
    monoidal
  rw [h1, h2, h3, hA.unit_section_mul_left]

/-- The section of the action whiskered by `A` and followed by the multiplication of the two
factors `A` is the bimodule section of the multiplication followed by the action on the first
factor. -/
theorem sec_whiskerRight_act_eq (hA : IsSeparableAlgebra A) (M : LocalMod A) :
    sec hA M ▷ A ≫ FreeMod.act A M.X = M.X ◁ hA.choose ≫ (α_ M.X A A).inv ≫ M.act ▷ A := by
  have h1 : sec hA M ▷ A ≫ FreeMod.act A M.X = (ρ_ M.X).inv ▷ A ≫ (M.X ◁ (η[A] ≫ hA.choose)) ▷ A ≫
      (α_ M.X A A).inv ▷ A ≫ (α_ (M.X ⊗ A) A A).hom ≫ (M.X ⊗ A) ◁ μ[A] ≫ M.act ▷ A := by
    simp only [sec, FreeMod.act, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, whisker_exchange]
  have h2 : (ρ_ M.X).inv ▷ A ≫ (M.X ◁ (η[A] ≫ hA.choose)) ▷ A ≫
      (α_ M.X A A).inv ▷ A ≫ (α_ (M.X ⊗ A) A A).hom ≫ (M.X ⊗ A) ◁ μ[A] ≫ M.act ▷ A =
      M.X ◁ ((λ_ A).inv ≫ (η[A] ≫ hA.choose) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫
        (α_ M.X A A).inv ≫ M.act ▷ A := by
    monoidal
  rw [h1, h2, hA.unit_section_mul_right]

/-- The section of the action is a morphism of modules from `M` to the free module on `M`. -/
theorem act_sec (hA : IsSeparableAlgebra A) (M : LocalMod A) :
    M.act ≫ sec hA M = sec hA M ▷ A ≫ FreeMod.act A M.X := by
  rw [act_sec_eq, sec_whiskerRight_act_eq]

/-- The multiplication of the two factors `A` of the free module on `M` followed by the action
of `A` on `M` is the action applied twice. -/
theorem freeModAct_act (M : LocalMod A) :
    FreeMod.act A M.X ≫ M.act = M.act ▷ A ≫ M.act := by
  rw [FreeMod.act, Category.assoc, M.act_mul, Iso.hom_inv_id_assoc]

/-- The idempotent endomorphism of the free module on `M` that cuts out `M`: the morphism
`sec hA M` as a morphism of free modules. -/
noncomputable def idem (hA : IsSeparableAlgebra A) (M : LocalMod A) :
    (FreeMod.of M.X : FreeMod A) ⟶ FreeMod.of M.X :=
  ⟨sec hA M⟩

/-- The morphism of `C` of the idempotent of `M` is the section of the action. -/
@[simp] theorem idem_hom (hA : IsSeparableAlgebra A) (M : LocalMod A) :
    (idem hA M).hom = sec hA M := rfl

/-- A morphism of free modules with values in the free module on `M`, followed by the
idempotent of `M`, is the morphism followed by the action and its section. -/
theorem comp_idem_hom (hA : IsSeparableAlgebra A) (M : LocalMod A) {V : FreeMod A}
    (φ : V ⟶ FreeMod.of M.X) : (φ ≫ idem hA M).hom = φ.hom ≫ M.act ≫ sec hA M := by
  rw [FreeMod.comp_hom, idem_hom, act_sec]

/-- A morphism of free modules with values in the free module on `M` is fixed by the
idempotent of `M` exactly when it is its composite with the action followed by the section. -/
theorem comp_idem_eq_iff (hA : IsSeparableAlgebra A) (M : LocalMod A) {V : FreeMod A}
    (φ : V ⟶ FreeMod.of M.X) : φ ≫ idem hA M = φ ↔ (φ.hom ≫ M.act) ≫ sec hA M = φ.hom := by
  rw [FreeMod.Hom.ext_iff, comp_idem_hom, Category.assoc]

/-- The composite of two morphisms of free modules, the second with values in the free module
on `M`, followed by the action of `A` on `M`. -/
theorem comp_hom_act (M : LocalMod A) {V W : FreeMod A} (ψ : V ⟶ W)
    (φ : W ⟶ FreeMod.of M.X) :
    (ψ ≫ φ).hom ≫ M.act = ψ.hom ≫ (φ.hom ≫ M.act) ▷ A ≫ M.act := by
  rw [FreeMod.comp_hom, Category.assoc, Category.assoc, freeModAct_act, comp_whiskerRight,
    Category.assoc]

/-- The morphism `sec hA M` of free modules is idempotent. -/
theorem idem_comp_idem (hA : IsSeparableAlgebra A) (M : LocalMod A) :
    idem hA M ≫ idem hA M = idem hA M := by
  rw [comp_idem_eq_iff, idem_hom, sec_act, Category.id_comp]

/-- Two morphisms of free modules with values in the free module on `M` that are fixed by the
idempotent of `M` are equal when they agree after the action of `A` on `M`. -/
theorem hom_ext_of_comp_idem (hA : IsSeparableAlgebra A) (M : LocalMod A) {V : FreeMod A}
    {φ ψ : V ⟶ FreeMod.of M.X} (hφ : φ ≫ idem hA M = φ) (hψ : ψ ≫ idem hA M = ψ)
    (h : φ.hom ≫ M.act = ψ.hom ≫ M.act) : φ = ψ := by
  ext
  rw [← (comp_idem_eq_iff hA M φ).1 hφ, ← (comp_idem_eq_iff hA M ψ).1 hψ, h]

/-- The retract of the free module on `M` cut out by the idempotent of `M`. -/
noncomputable def toProjModObj (hA : IsSeparableAlgebra A) (M : LocalMod A) : ProjMod A :=
  ⟨FreeMod.of M.X, idem hA M, idem_comp_idem hA M⟩

/-- A morphism `f` of modules followed by the section of the action on its target is the
section of the action on its source followed by `f` on the free modules. -/
theorem comp_sec {M N : LocalMod A} (hA : IsSeparableAlgebra A) (f : M.X ⟶ N.X)
    (hf : M.act ≫ f = f ▷ A ≫ N.act) :
    sec hA M ≫ (f ≫ sec hA N) ▷ A ≫ FreeMod.act A N.X = f ≫ sec hA N := by
  rw [comp_whiskerRight, Category.assoc, ← act_sec, ← Category.assoc (f ▷ A), ← hf,
    Category.assoc, sec_act_assoc]

/-- A morphism `f` of modules gives the morphism `f ≫ sec hA N` of free modules, which is
fixed by the idempotents of the two modules. -/
theorem idem_comp_map_comp_idem (hA : IsSeparableAlgebra A) {M N : LocalMod A} (f : M.X ⟶ N.X)
    (hf : M.act ≫ f = f ▷ A ≫ N.act) :
    idem hA M ≫ (⟨f ≫ sec hA N⟩ : (FreeMod.of M.X : FreeMod A) ⟶ FreeMod.of N.X) ≫ idem hA N =
      ⟨f ≫ sec hA N⟩ := by
  have h1 : (⟨f ≫ sec hA N⟩ : (FreeMod.of M.X : FreeMod A) ⟶ FreeMod.of N.X) ≫ idem hA N =
      ⟨f ≫ sec hA N⟩ := by
    rw [comp_idem_eq_iff]
    change ((f ≫ sec hA N) ≫ N.act) ≫ sec hA N = f ≫ sec hA N
    rw [Category.assoc f, sec_act, Category.comp_id]
  rw [h1]
  ext
  exact comp_sec hA f hf

/-- **Modules over a separable algebra are retracts of free modules.**  The functor from the
local modules over a separable algebra `A` to the retracts of free `A`-modules: a module `M`
goes to the free module on `M` with the idempotent `sec hA M`, and a morphism `f : M ⟶ N` of
modules to the morphism `f ≫ sec hA N` of free modules. -/
noncomputable def toProjMod (hA : IsSeparableAlgebra A) : LocalMod A ⥤ ProjMod A where
  obj M := toProjModObj hA M
  map {M N} f := ⟨⟨f.1 ≫ sec hA N⟩, idem_comp_map_comp_idem hA f.1 f.2⟩
  map_id M := by
    apply Karoubi.Hom.ext
    ext
    exact Category.id_comp _
  map_comp {M N K} f g := by
    apply Karoubi.Hom.ext
    ext
    change (f.1 ≫ g.1) ≫ sec hA K = (f.1 ≫ sec hA N) ≫ (g.1 ≫ sec hA K) ▷ A ≫ FreeMod.act A K.X
    rw [Category.assoc, Category.assoc, comp_sec hA g.1 g.2]

/-- The morphism of `C` from the generating object of a retract `U` of a free module to a
module `N` that corresponds to a morphism `φ` from `U` to the image of `N`: the morphism `φ`
followed by the action of `A` on `N`. -/
noncomputable def ev (hA : IsSeparableAlgebra A) {U : ProjMod A} {N : LocalMod A}
    (φ : U ⟶ (toProjMod hA).obj N) : U.X.obj ⟶ N.X :=
  φ.f.hom ≫ N.act

/-- Two morphisms of retracts of free modules with values in the image of a module `N` are
equal when the corresponding morphisms to `N` are. -/
theorem toProjMod_hom_ext (hA : IsSeparableAlgebra A) {U : ProjMod A} {N : LocalMod A}
    {φ ψ : U ⟶ (toProjMod hA).obj N} (h : ev hA φ = ev hA ψ) : φ = ψ :=
  Karoubi.Hom.ext (hom_ext_of_comp_idem hA N (Karoubi.comp_p φ) (Karoubi.comp_p ψ) h)

/-- The morphism to a module that corresponds to a composite. -/
theorem ev_comp (hA : IsSeparableAlgebra A) {U V : ProjMod A} {N : LocalMod A} (ψ : U ⟶ V)
    (φ : V ⟶ (toProjMod hA).obj N) : ev hA (ψ ≫ φ) = ψ.f.hom ≫ ev hA φ ▷ A ≫ N.act :=
  comp_hom_act N ψ.f φ.f

/-- The morphism to a module `N` that corresponds to a morphism from a retract `U` of a free
module is fixed by the idempotent of `U`. -/
theorem p_ev (hA : IsSeparableAlgebra A) {U : ProjMod A} {N : LocalMod A}
    (φ : U ⟶ (toProjMod hA).obj N) : U.p.hom ≫ ev hA φ ▷ A ≫ N.act = ev hA φ :=
  (comp_hom_act N U.p φ.f).symm.trans (congrArg (fun t : U.X ⟶ FreeMod.of N.X => t.hom ≫ N.act)
    (Karoubi.p_comp φ))

/-- The morphism from a retract `U` of a free module to the image of a module `N` given by a
morphism `g` of `C` from the generating object of `U` to `N` that is fixed by the idempotent
of `U`: the morphism `g ≫ sec hA N` of free modules. -/
noncomputable def lift (hA : IsSeparableAlgebra A) {U : ProjMod A} {N : LocalMod A}
    (g : U.X.obj ⟶ N.X) (hg : U.p.hom ≫ g ▷ A ≫ N.act = g) : U ⟶ (toProjMod hA).obj N :=
  ⟨⟨g ≫ sec hA N⟩, by
    have h1 : (⟨g ≫ sec hA N⟩ : U.X ⟶ FreeMod.of N.X) ≫ idem hA N = ⟨g ≫ sec hA N⟩ := by
      rw [comp_idem_eq_iff]
      change ((g ≫ sec hA N) ≫ N.act) ≫ sec hA N = g ≫ sec hA N
      rw [Category.assoc g, sec_act, Category.comp_id]
    change U.p ≫ (⟨g ≫ sec hA N⟩ : U.X ⟶ FreeMod.of N.X) ≫ idem hA N = ⟨g ≫ sec hA N⟩
    rw [h1]
    ext
    change U.p.hom ≫ (g ≫ sec hA N) ▷ A ≫ FreeMod.act A N.X = g ≫ sec hA N
    rw [comp_whiskerRight, Category.assoc, ← act_sec, ← Category.assoc (g ▷ A),
      ← Category.assoc U.p.hom, hg]⟩

/-- The morphism of `C` that corresponds to the morphism of retracts given by `g` is `g`. -/
@[simp] theorem ev_lift (hA : IsSeparableAlgebra A) {U : ProjMod A} {N : LocalMod A}
    (g : U.X.obj ⟶ N.X) (hg : U.p.hom ≫ g ▷ A ≫ N.act = g) : ev hA (lift hA g hg) = g := by
  change (g ≫ sec hA N) ≫ N.act = g
  rw [Category.assoc, sec_act, Category.comp_id]

/-- The morphism of `C` that corresponds to the image of a morphism `f` of modules is `f`. -/
theorem ev_map (hA : IsSeparableAlgebra A) {M N : LocalMod A} (f : M ⟶ N) :
    ev hA ((toProjMod hA).map f) = f.1 := by
  change (f.1 ≫ sec hA N) ≫ N.act = f.1
  rw [Category.assoc f.1, sec_act, Category.comp_id]

/-- The morphism to a module that corresponds to a composite with the image of a morphism `f`
of modules is the composite with `f`. -/
theorem ev_comp_map (hA : IsSeparableAlgebra A) {U : ProjMod A} {M N : LocalMod A}
    (ψ : U ⟶ (toProjMod hA).obj M) (f : M ⟶ N) :
    ev hA (ψ ≫ (toProjMod hA).map f) = ev hA ψ ≫ f.1 :=
  calc ev hA (ψ ≫ (toProjMod hA).map f)
      = ψ.f.hom ≫ ev hA ((toProjMod hA).map f) ▷ A ≫ N.act := ev_comp hA ψ _
    _ = ψ.f.hom ≫ f.1 ▷ A ≫ N.act :=
      congrArg (fun t : M.X ⟶ N.X => ψ.f.hom ≫ t ▷ A ≫ N.act) (ev_map hA f)
    _ = ψ.f.hom ≫ M.act ≫ f.1 := congrArg (fun t => ψ.f.hom ≫ t) f.2.symm
    _ = ev hA ψ ≫ f.1 := (Category.assoc _ _ _).symm

/-- A morphism `g : M ⟶ N` of `C` between modules that is fixed by the section of the action
on `M` is a morphism of modules. -/
theorem act_comp_of_sec_comp (hA : IsSeparableAlgebra A) {M N : LocalMod A} (g : M.X ⟶ N.X)
    (hg : sec hA M ≫ g ▷ A ≫ N.act = g) : M.act ≫ g = g ▷ A ≫ N.act := by
  have h2 : M.act ≫ sec hA M ≫ g ▷ A ≫ N.act = (sec hA M ≫ g ▷ A ≫ N.act) ▷ A ≫ N.act := by
    rw [← Category.assoc, act_sec, Category.assoc, ← FreeMod.act_naturality_assoc, freeModAct_act,
      comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
  calc M.act ≫ g = M.act ≫ sec hA M ≫ g ▷ A ≫ N.act := by rw [hg]
    _ = (sec hA M ≫ g ▷ A ≫ N.act) ▷ A ≫ N.act := h2
    _ = g ▷ A ≫ N.act := by rw [hg]

/-- The morphism of `C` that corresponds to a morphism between the images of two modules is a
morphism of modules. -/
theorem act_ev (hA : IsSeparableAlgebra A) {M N : LocalMod A}
    (φ : (toProjMod hA).obj M ⟶ (toProjMod hA).obj N) :
    M.act ≫ ev hA φ = ev hA φ ▷ A ≫ N.act :=
  act_comp_of_sec_comp hA (ev hA φ) (p_ev hA φ)

/-- The functor from the modules over a separable algebra to the retracts of free modules is
full: a morphism `φ` between the images of `M` and `N` is the image of `φ` followed by the
action of `A` on `N`. -/
instance toProjMod_full (hA : IsSeparableAlgebra A) : (toProjMod hA).Full where
  map_surjective φ :=
    ⟨⟨ev hA φ, act_ev hA φ⟩, toProjMod_hom_ext hA (ev_map hA _)⟩

/-- The functor from the modules over a separable algebra to the retracts of free modules is
faithful. -/
instance toProjMod_faithful (hA : IsSeparableAlgebra A) : (toProjMod hA).Faithful where
  map_injective {M N} f g h := by
    apply Subtype.ext
    have hf := ev_map hA f
    rw [h, ev_map] at hf
    exact hf.symm

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The functor from the modules over a separable algebra to the retracts of free modules is
additive. -/
instance toProjMod_additive (hA : IsSeparableAlgebra A) : (toProjMod hA).Additive where
  map_add {_ N} {f g} := by
    apply Karoubi.Hom.ext
    ext
    exact Preadditive.add_comp _ _ _ f.1 g.1 (sec hA N)

/-- The functor from the modules over a separable algebra to the retracts of free modules is
linear. -/
instance toProjMod_linear (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    (hA : IsSeparableAlgebra A) : (toProjMod hA).Linear k where
  map_smul {_ N} f c := by
    apply Karoubi.Hom.ext
    ext
    exact Linear.smul_comp _ N.X _ c f.1 (sec hA N)

end Preadditive

end LocalMod

end TensorCat
