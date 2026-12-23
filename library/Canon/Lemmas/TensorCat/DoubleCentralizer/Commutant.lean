/-
A module endofunctor that commutes with every module endofunctor is the action of a central
object.
-/
import Canon.Lemmas.TensorCat.CenterAction
import Canon.Lemmas.TensorCat.DoubleDual.Commutant

/-!
# Module endofunctors that commute with the dual category

Let `C` act on `M`. The double centralizer property says that the functors which commute with all
module endofunctors of `M` are the actions `Z ⊙ₗ -` of the objects `Z` of `C`, and that the natural
transformations which do so are the actions of the morphisms of `C`
(`TensorCat.DoubleCentralizer.IsDoubleCentralizer`).

* It holds in the setting of `Canon.Lemmas.TensorCat.DoubleCentralizer.Basic` if idempotents split
  in `C` (`TensorCat.DoubleCentralizer.isDoubleCentralizer`).
* Let `F` be a module endofunctor of `M` with isomorphisms `γ H : H ⊗ F ≅ F ⊗ H`, natural and
  multiplicative in the module endofunctor `H`. The property makes `F` the action of an object `Z`,
  and the module structure of `F` gives `Z` a half-braiding. So `F` is the module endofunctor of a
  central object (`TensorCat.DoubleCentralizer.IsDoubleCentralizer.exists_centerObj_iso`).
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

noncomputable section

namespace TensorCat.DoubleCentralizer

section Swap

variable {k : Type w} [Ring k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  (F : ModuleEnd k C M) (γ : ∀ H : ModuleEnd k C M, H ⊗ F ≅ F ⊗ H)

/-- The component at `n` of the isomorphism by which `F` commutes with `H`. -/
def swapApp (H : ModuleEnd k C M) (n : M) :
    H.toFunctor.obj (F.toFunctor.obj n) ⟶ F.toFunctor.obj (H.toFunctor.obj n) :=
  (ModuleEnd.natTrans (γ H).hom).app n

/-- The component at `n` of the isomorphism by which `F` commutes with `H`, as an isomorphism. -/
def swapAppIso (H : ModuleEnd k C M) (n : M) :
    H.toFunctor.obj (F.toFunctor.obj n) ≅ F.toFunctor.obj (H.toFunctor.obj n) where
  hom := swapApp F γ H n
  inv := (ModuleEnd.natTrans (γ H).inv).app n
  hom_inv_id := congrArg (fun t => (ModuleEnd.natTrans t).app n) (γ H).hom_inv_id
  inv_hom_id := congrArg (fun t => (ModuleEnd.natTrans t).app n) (γ H).inv_hom_id

/-- The components by which `F` commutes with `H` are natural. -/
@[reassoc]
theorem swapApp_naturality (H : ModuleEnd k C M) {n n' : M} (g : n ⟶ n') :
    H.toFunctor.map (F.toFunctor.map g) ≫ swapApp F γ H n' =
      swapApp F γ H n ≫ F.toFunctor.map (H.toFunctor.map g) :=
  (ModuleEnd.natTrans (γ H).hom).naturality g

/-- The components by which `F` commutes with `H` respect the module structures. -/
@[reassoc]
theorem swapApp_δₗ (H : ModuleEnd k C M) (c : C) (n : M) :
    H.toFunctor.map (δₗ F.toFunctor c n) ≫ δₗ H.toFunctor c (F.toFunctor.obj n) ≫
        c ⊴ₗ swapApp F γ H n =
      swapApp F γ H (c ⊙ₗ n) ≫ F.toFunctor.map (δₗ H.toFunctor c n) ≫
        δₗ F.toFunctor c (H.toFunctor.obj n) := by
  have h := ModuleEnd.δₗ_natTrans (γ H).hom c n
  rw [ModuleEnd.δₗ_tensorObj, ModuleEnd.δₗ_tensorObj] at h
  exact (Category.assoc _ _ _).symm.trans h

variable {F γ} in
/-- The components by which `F` commutes with `H` are natural in `H`. -/
@[reassoc]
theorem swapApp_natTrans (hnat : ∀ {H H' : ModuleEnd k C M} (f : H ⟶ H'),
      f ▷ F ≫ (γ H').hom = (γ H).hom ≫ F ◁ f)
    {H H' : ModuleEnd k C M} (f : H ⟶ H') (n : M) :
    (ModuleEnd.natTrans f).app (F.toFunctor.obj n) ≫ swapApp F γ H' n =
      swapApp F γ H n ≫ F.toFunctor.map ((ModuleEnd.natTrans f).app n) :=
  congrArg (fun t => (ModuleEnd.natTrans t).app n) (hnat f)

variable (k C M) in
/-- **The double centralizer property** of the action of `C` on `M`: the functors and the natural
transformations that commute with all module endofunctors of `M` come from `C`. -/
structure IsDoubleCentralizer : Prop where
  /-- Morphisms that act equally on every object of `M` are equal. -/
  hom_ext {X Y : C} {f g : X ⟶ Y} (h : ∀ n : M, f ⊵ₗ n = g ⊵ₗ n) : f = g
  /-- A natural transformation `W ⊙ₗ - ⟶ Z ⊙ₗ -` that commutes with all module endofunctors is the
  action of a morphism `W ⟶ Z`. -/
  exists_hom {W Z : C} (η : ∀ n : M, W ⊙ₗ n ⟶ Z ⊙ₗ n)
    (hnat : ∀ {n n' : M} (g : n ⟶ n'), W ⊴ₗ g ≫ η n' = η n ≫ Z ⊴ₗ g)
    (hη : ∀ (H : ModuleEnd k C M) (n : M), H.toFunctor.map (η n) ≫ δₗ H.toFunctor Z n =
      δₗ H.toFunctor W n ≫ η (H.toFunctor.obj n)) : ∃ φ : W ⟶ Z, ∀ n, φ ⊵ₗ n = η n
  /-- A functor that commutes with all module endofunctors is the action of an object. -/
  exists_obj (F : M ⥤ M) [F.Additive] [F.Linear k] [PreservesFiniteColimits F]
    (γ : ∀ (H : ModuleEnd k C M) (n : M), H.toFunctor.obj (F.obj n) ≅ F.obj (H.toFunctor.obj n))
    (hγn : ∀ (H : ModuleEnd k C M) {n n' : M} (g : n ⟶ n'),
      H.toFunctor.map (F.map g) ≫ (γ H n').hom = (γ H n).hom ≫ F.map (H.toFunctor.map g))
    (hnat : ∀ {H H' : ModuleEnd k C M} (f : H ⟶ H') (n : M),
      (ModuleEnd.natTrans f).app (F.obj n) ≫ (γ H' n).hom =
        (γ H n).hom ≫ F.map ((ModuleEnd.natTrans f).app n))
    (hmul : ∀ (H H' : ModuleEnd k C M) (n : M), (γ (H ⊗ H') n).hom =
      H.toFunctor.map (γ H' n).hom ≫ (γ H (H'.toFunctor.obj n)).hom) :
    ∃ (Z : C) (ψ : ∀ n : M, Z ⊙ₗ n ≅ F.obj n),
      (∀ {n n' : M} (g : n ⟶ n'), Z ⊴ₗ g ≫ (ψ n').hom = (ψ n).hom ≫ F.map g) ∧
      ∀ (H : ModuleEnd k C M) (n : M), H.toFunctor.map (ψ n).hom ≫ (γ H n).hom =
        δₗ H.toFunctor Z n ≫ (ψ (H.toFunctor.obj n)).hom

end Swap

section Retraction

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [IsIdempotentComplete C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M] [IsLocallyFinite k M]
  [IsSemisimple M]

/-- **The double centralizer theorem.** The double centralizer property holds if the unit of the
internal endomorphisms of an object of `M` has a retraction. -/
theorem isDoubleCentralizer {m : M} (ih : ∀ p : M, InternalHom C m p) {u' : (ih m).obj ⟶ 𝟙_ C}
    (hu : (ih m).unit ≫ u' = 𝟙 _) : IsDoubleCentralizer k C M where
  hom_ext := hom_ext ih hu
  exists_hom := exists_eq_actionHomLeft ih hu
  exists_obj F _ _ _ γ hγn hnat hmul := DoubleDual.exists_action_iso ih hu F γ hγn hnat hmul

end Retraction

/-- Two commutative squares of a functor `H` with a common side compose to one. -/
theorem square_comp {M : Type u₂} [Category.{v₂} M] {H : M ⥤ M} {x y z : M} {x' y' z' : M}
    (f : x ⟶ y) (g : y ⟶ z) {a : H.obj x ⟶ x'} {b : H.obj y ⟶ y'} {c : H.obj z ⟶ z'} {f' : x' ⟶ y'}
    {g' : y' ⟶ z'} (hf : H.map f ≫ b = a ≫ f') (hg : H.map g ≫ c = b ≫ g') :
    H.map (f ≫ g) ≫ c = a ≫ f' ≫ g' := by
  rw [H.map_comp, Category.assoc, hg, reassoc_of% hf]

namespace IsDoubleCentralizer

variable {k : Type w} [Ring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] (h : IsDoubleCentralizer k C M)

include h

omit [Preadditive C] [Linear k C] [ActionLinear k C M] in
/-- A natural isomorphism `W ⊙ₗ - ≅ Z ⊙ₗ -` that commutes with all module endofunctors is the
action of an isomorphism `W ≅ Z`. -/
theorem exists_iso {W Z : C} (η : ∀ n : M, W ⊙ₗ n ≅ Z ⊙ₗ n)
    (hnat : ∀ {n n' : M} (g : n ⟶ n'), W ⊴ₗ g ≫ (η n').hom = (η n).hom ≫ Z ⊴ₗ g)
    (hη : ∀ (H : ModuleEnd k C M) (n : M), H.toFunctor.map (η n).hom ≫ δₗ H.toFunctor Z n =
      δₗ H.toFunctor W n ≫ (η (H.toFunctor.obj n)).hom) :
    ∃ φ : W ≅ Z, ∀ n, φ.hom ⊵ₗ n = (η n).hom := by
  obtain ⟨f, hf⟩ := h.exists_hom (fun n => (η n).hom) hnat hη
  obtain ⟨g, hg⟩ := h.exists_hom (fun n => (η n).inv)
    (fun {n n'} g => by rw [← cancel_epi (η n).hom, ← reassoc_of% hnat g]; simp)
    (fun H n => by
      rw [← cancel_epi (H.toFunctor.map (η n).hom), reassoc_of% hη H n,
        ← H.toFunctor.map_comp_assoc]
      simp)
  refine ⟨⟨f, g, h.hom_ext fun n => ?_, h.hom_ext fun n => ?_⟩, hf⟩
  · rw [comp_actionHomLeft, hf, hg, Iso.hom_inv_id, id_actionHomLeft]
  · rw [comp_actionHomLeft, hf, hg, Iso.inv_hom_id, id_actionHomLeft]

/-- **A module endofunctor that commutes with the dual category is that of a central
object**, by an isomorphism that commutes with every module endofunctor. -/
theorem exists_centerObj_iso [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
    (F : ModuleEnd k C M) (γ : ∀ H : ModuleEnd k C M, H ⊗ F ≅ F ⊗ H)
    (hnat : ∀ {H H' : ModuleEnd k C M} (f : H ⟶ H'), f ▷ F ≫ (γ H').hom = (γ H).hom ≫ F ◁ f)
    (hmul : ∀ (H H' : ModuleEnd k C M) (n : M), swapApp F γ (H ⊗ H') n =
      H.toFunctor.map (swapApp F γ H' n) ≫ swapApp F γ H (H'.toFunctor.obj n)) :
    ∃ (Z : Center C) (e : centerObj k M Z ≅ F), ∀ (H : ModuleEnd k C M) (n : M),
      H.toFunctor.map ((ModuleEnd.natTrans e.hom).app n) ≫ swapApp F γ H n =
        δₗ H.toFunctor Z.1 n ≫ (ModuleEnd.natTrans e.hom).app (H.toFunctor.obj n) := by
  obtain ⟨Z, ψ, hψn, hψH⟩ := h.exists_obj F.toFunctor (swapAppIso F γ)
    (fun H _ _ g => swapApp_naturality F γ H g) (swapApp_natTrans hnat) hmul
  change ∀ (H : ModuleEnd k C M) (n : M), H.toFunctor.map (ψ n).hom ≫ swapApp F γ H n =
    δₗ H.toFunctor Z n ≫ (ψ (H.toFunctor.obj n)).hom at hψH
  have hψH' : ∀ (H : ModuleEnd k C M) (n : M),
      H.toFunctor.map (ψ n).inv ≫ δₗ H.toFunctor Z n =
        swapApp F γ H n ≫ (ψ (H.toFunctor.obj n)).inv := fun H n => by
    rw [← cancel_mono (ψ (H.toFunctor.obj n)).hom, Category.assoc, ← hψH,
      ← H.toFunctor.map_comp_assoc]
    simp
  have hψn' : ∀ {n n' : M} (g : n ⟶ n'),
      F.toFunctor.map g ≫ (ψ n').inv = (ψ n).inv ≫ Z ⊴ₗ g := fun {n n'} g => by
    rw [← cancel_mono (ψ n').hom, Category.assoc, Category.assoc, hψn]
    simp
  -- the module structure of `F`, read on `Z`
  let mv : ∀ (c : C) (n : M), c ⊙ₗ Z ⊙ₗ n ⟶ Z ⊙ₗ c ⊙ₗ n := fun c n =>
    c ⊴ₗ (ψ n).hom ≫ μₗ F.toFunctor c n ≫ (ψ (c ⊙ₗ n)).inv
  have hb : ∀ c : C, ∃ b : c ⊗ Z ≅ Z ⊗ c,
      ∀ n, b.hom ⊵ₗ n = (αₗ c Z n).hom ≫ mv c n ≫ (αₗ Z c n).inv := by
    intro c
    refine h.exists_iso (fun n =>
      { hom := (αₗ c Z n).hom ≫ mv c n ≫ (αₗ Z c n).inv
        inv := (αₗ Z c n).hom ≫ ((ψ (c ⊙ₗ n)).hom ≫ δₗ F.toFunctor c n ≫
          c ⊴ₗ (ψ n).inv) ≫ (αₗ c Z n).inv
        hom_inv_id := by simp [mv]
        inv_hom_id := by simp [mv] }) (fun {n n'} g => ?_) (fun H n => ?_)
    · dsimp only [mv]
      rw [tensor_actionHomRight_assoc, tensor_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, hψn]
      simp only [actionHomRight_comp_assoc, μₗ_naturality_right_assoc]
      rw [reassoc_of% hψn']
    · dsimp only [mv]
      have s₁ : H.toFunctor.map (αₗ c Z n).hom ≫
          δₗ H.toFunctor c (Z ⊙ₗ n) ≫ c ⊴ₗ δₗ H.toFunctor Z n =
          δₗ H.toFunctor (c ⊗ Z) n ≫ (αₗ c Z (H.toFunctor.obj n)).hom :=
        (δₗ_associativity H.toFunctor c Z n).symm
      have s₂ : H.toFunctor.map (c ⊴ₗ (ψ n).hom) ≫
          δₗ H.toFunctor c (F.toFunctor.obj n) ≫ c ⊴ₗ swapApp F γ H n =
          (δₗ H.toFunctor c (Z ⊙ₗ n) ≫ c ⊴ₗ δₗ H.toFunctor Z n) ≫
            c ⊴ₗ (ψ (H.toFunctor.obj n)).hom := by
        rw [δₗ_naturality_right_assoc, ← actionHomRight_comp, hψH]
        simp
      have s₃ : H.toFunctor.map (μₗ F.toFunctor c n) ≫
          swapApp F γ H (c ⊙ₗ n) ≫ F.toFunctor.map (δₗ H.toFunctor c n) =
          (δₗ H.toFunctor c (F.toFunctor.obj n) ≫ c ⊴ₗ swapApp F γ H n) ≫
            μₗ F.toFunctor c (H.toFunctor.obj n) := by
        rw [← cancel_mono (δₗ F.toFunctor c (H.toFunctor.obj n)), Category.assoc,
          Category.assoc, ← swapApp_δₗ, ← H.toFunctor.map_comp_assoc]
        simp
      have s₄ : H.toFunctor.map (ψ (c ⊙ₗ n)).inv ≫
          δₗ H.toFunctor Z (c ⊙ₗ n) ≫ Z ⊴ₗ δₗ H.toFunctor c n =
          (swapApp F γ H (c ⊙ₗ n) ≫ F.toFunctor.map (δₗ H.toFunctor c n)) ≫
            (ψ (c ⊙ₗ H.toFunctor.obj n)).inv := by
        rw [reassoc_of% hψH', Category.assoc, hψn']
      have s₅ : H.toFunctor.map (αₗ Z c n).inv ≫ δₗ H.toFunctor (Z ⊗ c) n =
          (δₗ H.toFunctor Z (c ⊙ₗ n) ≫ Z ⊴ₗ δₗ H.toFunctor c n) ≫
            (αₗ Z c (H.toFunctor.obj n)).inv := by
        rw [Category.assoc, δₗ_associativity_inv]
      simpa only [Category.assoc] using
        square_comp _ _ s₁ (square_comp _ _ s₂ (square_comp _ _ s₃ (square_comp _ _ s₄ s₅)))
  choose b hb using hb
  let Z' : Center C := ⟨Z,
    { β := fun c => (b c).symm
      naturality := fun {c c'} f => by
        change Z ◁ f ≫ (b c').inv = (b c).inv ≫ f ▷ Z
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
        refine h.hom_ext fun n => ?_
        rw [comp_actionHomLeft, comp_actionHomLeft, hb, hb, whiskerLeft_actionHomLeft,
          whiskerRight_actionHomLeft]
        simp only [mv, Category.assoc, Iso.inv_hom_id_assoc]
        rw [← reassoc_of% hψn', ← μₗ_naturality_left_assoc, action_exchange_assoc]
      monoidal := fun c c' => by
        change (b (c ⊗ c')).inv = (α_ Z c c').inv ≫ (b c).inv ▷ c' ≫ (α_ c Z c').hom ≫
          c ◁ (b c').inv ≫ (α_ c c' Z).inv
        have h : (b (c ⊗ c')).hom = (α_ c c' Z).hom ≫ c ◁ (b c').hom ≫ (α_ c Z c').inv ≫
            (b c).hom ▷ c' ≫ (α_ Z c c').hom := by
          refine h.hom_ext fun n => ?_
          simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
            hb, mv, associator_hom_actionHomLeft, associator_inv_actionHomLeft,
            actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc, actionHomRight_inv_hom_assoc]
          rw [tensor_actionHomRight_assoc,
            ← reassoc_of% μₗ_associativity_inv F.toFunctor c c' n, reassoc_of% hψn']
        rw [← cancel_mono (b (c ⊗ c')).hom, Iso.inv_hom_id, h]
        simp }⟩
  have hact : ∀ (c : C) (n : M), (centerAction Z' c n).hom = mv c n := fun c n => by
    rw [centerAction_hom]
    change (αₗ c Z n).inv ≫ (b c).hom ⊵ₗ n ≫ (αₗ Z c n).hom = mv c n
    simp [hb]
  refine ⟨Z', ModuleEnd.isoMk (NatIso.ofComponents ψ (fun g => hψn g)) (fun c n => ?_),
    fun H n => hψH H n⟩
  change (centerAction Z' c n).inv ≫ c ⊴ₗ (ψ n).hom =
    (ψ (c ⊙ₗ n)).hom ≫ δₗ F.toFunctor c n
  rw [Iso.inv_comp_eq, hact]
  simp [mv]

end IsDoubleCentralizer

end TensorCat.DoubleCentralizer
