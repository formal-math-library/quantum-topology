import Canon.Other.Proofs.Category.RightModule.Action
import Canon.Other.Proofs.Lemmas.Category.FreeModuleCategory.Translation
import Canon.Other.Proofs.Lemmas.Category.InternalEnd.Basic
import Canon.Other.Proofs.Lemmas.Category.ModuleCategory.Generator

/-!
# The internal endomorphism algebra of an object of a module category

When acting on an object `m₀` has a right adjoint `U`, the object `A = U m₀` is an algebra and each
`U n` is a right module over it, so `U` gives a module functor to right `A`-modules. It is fully
faithful when the counit is a split epimorphism at every object.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 7.9.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonObj

namespace Canon.InternalEnd

universe v v₁ u u₁

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {M : Type u₁}
  [Category.{v₁} M] [MonoidalLeftAction C M] {m₀ : M} {U : M ⥤ C} (adj : actionRight C m₀ ⊣ U)

attribute [local instance] actionRightLeftLinear

/-- Internal morphism objects commute with the action. -/
noncomputable def lineator (c : C) (n : M) : c ⊗ U.obj n ≅ U.obj (c ⊙ₗ n) :=
  rightAdjointμIso adj c n

@[reassoc (attr := simp)]
theorem lineator_ev (c : C) (n : M) :
    (lineator adj c n).hom ⊵ₗ m₀ ≫ ev adj (c ⊙ₗ n) =
      (αₗ c (U.obj n) m₀).hom ≫ c ⊴ₗ ev adj n :=
  map_rightAdjointμ adj c n

/-- The lineator is natural in the acting object. -/
@[reassoc]
theorem lineator_naturality_left {c c' : C} (f : c ⟶ c') (n : M) :
    f ▷ U.obj n ≫ (lineator adj c' n).hom = (lineator adj c n).hom ≫ U.map (f ⊵ₗ n) :=
  rightAdjointμ_naturality_left adj f n

/-- The lineator is natural in the object acted on. -/
@[reassoc]
theorem lineator_naturality_right (c : C) {n n' : M} (g : n ⟶ n') :
    c ◁ U.map g ≫ (lineator adj c n').hom = (lineator adj c n).hom ≫ U.map (c ⊴ₗ g) :=
  rightAdjointμ_naturality_right adj c g

/-- The lineator is associative. -/
@[reassoc]
theorem lineator_associativity (c c' : C) (n : M) :
    (lineator adj (c ⊗ c') n).hom ≫ U.map (αₗ c c' n).hom =
      (α_ c c' (U.obj n)).hom ≫ c ◁ (lineator adj c' n).hom ≫
        (lineator adj c (c' ⊙ₗ n)).hom :=
  rightAdjointμ_associativity adj c c' n

theorem lineator_hom (c : C) (n : M) : (lineator adj c n).hom = tau adj c n :=
  ext adj (by rw [lineator_ev, tau_ev])

/-- The algebra of internal endomorphisms of `m₀`. -/
@[simps X]
noncomputable def alg : Mon C where
  X := U.obj m₀
  mon :=
    { one := one adj
      mul := act adj m₀
      one_mul := one_act adj
      mul_one := act_one adj m₀
      mul_assoc := by rw [act_mul] }

/-- The functor to right modules over the internal endomorphisms. -/
@[simps]
noncomputable def toModules : M ⥤ RightModule (alg adj).X where
  obj n := { X := U.obj n, act := act adj n, act_one := act_one adj n, act_mul := act_mul adj n }
  map g := { hom := U.map g, act_hom := act_naturality adj g }

/-- The comparison of the actions on internal morphism objects, as one of modules. -/
noncomputable def toModulesμIso (c : C) (n : M) :
    c ⊙ₗ (toModules adj).obj n ≅ (toModules adj).obj (c ⊙ₗ n) :=
  RightModule.isoMk (lineator adj c n) <| by
    change ((α_ c (U.obj n) (U.obj m₀)).hom ≫ c ◁ act adj n) ≫ (lineator adj c n).hom =
      (lineator adj c n).hom ▷ U.obj m₀ ≫ act adj (c ⊙ₗ n)
    refine ext adj ?_
    simp only [comp_actionHomLeft, Category.assoc, lineator_ev, act_ev, whiskerLeft_actionHomLeft,
      whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
    rw [← actionHomRight_comp, act_ev, ← action_exchange_assoc, lineator_ev]
    simp

/-- The functor to right modules is a module functor. -/
@[instance_reducible]
noncomputable def toModulesLeftLinear : (toModules adj).LeftLinear C :=
  leftLinearOfIso (toModulesμIso adj)
    (fun f n => RightModule.hom_ext _ _ (rightAdjointμ_naturality_left adj f n))
    (fun c _ _ g => RightModule.hom_ext _ _ (rightAdjointμ_naturality_right adj c g))
    (fun c c' n => RightModule.hom_ext _ _ (rightAdjointμ_associativity adj c c' n))
    (fun n => RightModule.hom_ext _ _ (rightAdjointμ_unitality (C := C) adj n))

section FullyFaithful

variable (hsplit : ∀ n : M, ∃ p : n ⟶ U.obj n ⊙ₗ m₀, p ≫ ev adj n = 𝟙 n)

include hsplit

omit [RigidCategory C] in
/-- The functor to modules is faithful when the evaluations are split epimorphisms. -/
theorem toModules_faithful : (toModules adj).Faithful where
  map_injective {n n'} g g' h := by
    obtain ⟨p, hp⟩ := hsplit n
    have h' : U.map g = U.map g' := congrArg RightModule.Hom.hom h
    calc g = p ≫ ev adj n ≫ g := by rw [reassoc_of% hp]
      _ = p ≫ ev adj n ≫ g' := by rw [← map_ev, h', map_ev]
      _ = g' := by rw [reassoc_of% hp]

/-- The functor to modules is full when the evaluations are split epimorphisms. -/
theorem toModules_full : (toModules adj).Full where
  map_surjective {n n'} φ := by
    obtain ⟨p, hp⟩ := hsplit n
    obtain ⟨f, hf, rfl⟩ : ∃ (f : U.obj n ⟶ U.obj n') (hf : act adj n ≫ f =
        f ▷ U.obj m₀ ≫ act adj n'), φ = { hom := f, act_hom := hf } := ⟨φ.hom, φ.act_hom, rfl⟩
    refine ⟨p ≫ f ⊵ₗ m₀ ≫ ev adj n', RightModule.hom_ext _ _ (ext adj ?_)⟩
    change U.map (p ≫ f ⊵ₗ m₀ ≫ ev adj n') ⊵ₗ m₀ ≫ ev adj n' = f ⊵ₗ m₀ ≫ ev adj n'
    rw [map_ev]
    -- the module structure makes `f` commute with the evaluations
    have h₁ : U.map (ev adj n) ≫ f = U.map (f ⊵ₗ m₀) ≫ U.map (ev adj n') := by
      rw [← cancel_epi (lineator adj (U.obj n) m₀).hom]
      have hnat : (lineator adj (U.obj n) m₀).hom ≫ U.map (f ⊵ₗ m₀) =
          f ▷ U.obj m₀ ≫ (lineator adj (U.obj n') m₀).hom :=
        (rightAdjointμ_naturality_left adj f m₀).symm
      rw [reassoc_of% hnat]
      exact (Category.assoc _ _ _).symm.trans hf
    calc ev adj n ≫ p ≫ f ⊵ₗ m₀ ≫ ev adj n'
        = U.map p ⊵ₗ m₀ ≫ ev adj (U.obj n ⊙ₗ m₀) ≫ f ⊵ₗ m₀ ≫ ev adj n' := by
          rw [map_ev_assoc]
      _ = U.map p ⊵ₗ m₀ ≫ U.map (f ⊵ₗ m₀ ≫ ev adj n') ⊵ₗ m₀ ≫ ev adj n' := by rw [map_ev]
      _ = (U.map (p ≫ ev adj n) ≫ f) ⊵ₗ m₀ ≫ ev adj n' := by
          rw [U.map_comp, U.map_comp, ← h₁, Category.assoc]
          simp only [comp_actionHomLeft, Category.assoc]
      _ = _ := by rw [hp, U.map_id, Category.id_comp]

end FullyFaithful

end Canon.InternalEnd
