import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.Lemmas.TensorCat.MoritaEquivalence

/-!
# The module category of a categorical Morita equivalence

Let `C` and `D` be fusion categories and let `D` be, with the reversed tensor product, the dual
category of an exact `C`-module category `M`. Then `M` may be taken with objects in the universe
`max u₁ v₁`, it is semisimple and finite, and it is indecomposable: it is not zero, and a
splitting `M ≌ M₁ × M₂` as module categories gives an idempotent endomorphism of the identity
module functor, a scalar as the unit object of the dual category is simple, so one of the two
parts is zero.

* `TensorCat.MoritaCentre.isIndecomposableModuleCategory_of_bijective`: scalar endomorphisms
  of the identity module functor give indecomposability.
* `TensorCat.MoritaCentre.indecomposable_of_isExactModuleCategory`: an exact module category
  whose dual category is a tensor category is finite, semisimple and indecomposable.
* `TensorCat.MoritaCentre.exists_indecomposable_of_isMoritaEquivalent`: the module category of
  a Morita equivalence of fusion categories.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w v₁ u₁ v₂ u₂ v₃ u₃

namespace TensorCat.MoritaCentre

/-- Two morphisms that factor through zero objects are equal. -/
theorem eq_of_factor_isZero {N : Type*} [Category N] {z z' a b : N} (hz : IsZero z)
    (hz' : IsZero z') (f : a ⟶ z) (g : z ⟶ b) (f' : a ⟶ z') (g' : z' ⟶ b) : f ≫ g = f' ≫ g' := by
  rw [hz.eq_of_src g (hz.to_ z' ≫ g'), ← Category.assoc, hz'.eq_of_tgt (f ≫ hz.to_ z') f']

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

section Split

variable {M : Type u₂} [Category.{v₂} M] [Preadditive M] [HasZeroObject M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- A module category with a nonzero object in which the endomorphisms of the identity module
functor are scalars is indecomposable. -/
theorem isIndecomposableModuleCategory_of_bijective (hne : ¬ ∀ m : M, IsZero m)
    (hsc : ∀ ν : ∀ n : M, n ⟶ n, (∀ {n n' : M} (f : n ⟶ n'), f ≫ ν n' = ν n ≫ f) →
      (∀ (c : C) (n : M), ν (c ⊙ₗ n) = c ⊴ₗ ν n) → ∃ a : k, ∀ n, ν n = a • 𝟙 n) :
    IsIndecomposableModuleCategory C M := by
  refine ⟨hne, fun M₁ M₂ _ _ _ _ F _ _ => ?_⟩
  obtain ⟨z, hz⟩ := HasZeroObject.zero (C := M)
  have hFz : ∀ x : M, IsZero x → IsZero (F.obj x).1 ∧ IsZero (F.obj x).2 := by
    intro x hx
    have h1 : ∀ Y, Subsingleton (F.obj x ⟶ Y) := fun Y => ⟨fun f g =>
      (cancel_mono (F.objObjPreimageIso Y).inv).1 <| by
        obtain ⟨f', hf'⟩ := F.map_surjective (f ≫ (F.objObjPreimageIso Y).inv)
        obtain ⟨g', hg'⟩ := F.map_surjective (g ≫ (F.objObjPreimageIso Y).inv)
        rw [← hf', ← hg', hx.eq_of_src f' g']⟩
    have h2 : ∀ Y, Subsingleton (Y ⟶ F.obj x) := fun Y => ⟨fun f g =>
      (cancel_epi (F.objObjPreimageIso Y).hom).1 <| by
        obtain ⟨f', hf'⟩ := F.map_surjective ((F.objObjPreimageIso Y).hom ≫ f)
        obtain ⟨g', hg'⟩ := F.map_surjective ((F.objObjPreimageIso Y).hom ≫ g)
        rw [← hf', ← hg', hx.eq_of_tgt f' g']⟩
    have hto : ∀ Y, Nonempty (F.obj x ⟶ Y) := fun Y =>
      ⟨F.map (hx.to_ _) ≫ (F.objObjPreimageIso Y).hom⟩
    have hfrom : ∀ Y, Nonempty (Y ⟶ F.obj x) := fun Y =>
      ⟨(F.objObjPreimageIso Y).inv ≫ F.map (hx.from_ _)⟩
    refine ⟨⟨fun b => ?_, fun b => ?_⟩, ⟨fun b => ?_, fun b => ?_⟩⟩
    · obtain ⟨u⟩ := hto (b, (F.obj x).2)
      exact ⟨⟨⟨u.1⟩, fun v => (congrArg Prod.fst
        ((h1 (b, (F.obj x).2)).elim ((v, u.2) : F.obj x ⟶ (b, (F.obj x).2)) u))⟩⟩
    · obtain ⟨u⟩ := hfrom (b, (F.obj x).2)
      exact ⟨⟨⟨u.1⟩, fun v => (congrArg Prod.fst
        ((h2 (b, (F.obj x).2)).elim ((v, u.2) : (b, (F.obj x).2) ⟶ F.obj x) u))⟩⟩
    · obtain ⟨u⟩ := hto ((F.obj x).1, b)
      exact ⟨⟨⟨u.2⟩, fun v => (congrArg Prod.snd
        ((h1 ((F.obj x).1, b)).elim ((u.1, v) : F.obj x ⟶ ((F.obj x).1, b)) u))⟩⟩
    · obtain ⟨u⟩ := hfrom ((F.obj x).1, b)
      exact ⟨⟨⟨u.2⟩, fun v => (congrArg Prod.snd
        ((h2 ((F.obj x).1, b)).elim ((u.1, v) : ((F.obj x).1, b) ⟶ F.obj x) u))⟩⟩
  obtain ⟨hz₁, hz₂⟩ := hFz z hz
  have hact : ∀ c : C, IsZero (c ⊙ₗ (F.obj z).2) := by
    intro c
    have h0 : IsZero (c ⊙ₗ z) := by
      rw [IsZero.iff_id_eq_zero, ← actionHomRight_id, hz.eq_of_src (𝟙 z) 0]
      exact ActionLinear.actionHomRight_zero (k := k) c z z
    have i := Functor.LeftLinear.μₗIso F c z
    exact (hFz _ h0).2.of_iso ((CategoryTheory.Prod.snd M₁ M₂).mapIso i)
  let e : ∀ n : M, F.obj n ⟶ F.obj n := fun n => (𝟙 _, hz₂.from_ _ ≫ hz₂.to_ _)
  let ν : ∀ n : M, n ⟶ n := fun n => F.preimage (e n)
  have hν : ∀ n, F.map (ν n) = e n := fun n => F.map_preimage (e n)
  obtain ⟨a, ha⟩ := hsc ν
    (fun {n n'} f => F.map_injective <| by
      rw [F.map_comp, F.map_comp, hν, hν]
      refine Prod.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
      change (F.map f).2 ≫ hz₂.from_ _ ≫ hz₂.to_ _ = (hz₂.from_ _ ≫ hz₂.to_ _) ≫ (F.map f).2
      rw [← Category.assoc, Category.assoc (hz₂.from_ _)]
      exact eq_of_factor_isZero hz₂ hz₂ _ _ _ _)
    (fun c n => F.map_injective <| by
      rw [← cancel_epi (μₗ F c n), hν, ← μₗ_naturality_right, hν]
      refine Prod.hom_ext ?_ ?_
      · change (μₗ F c n).1 ≫ 𝟙 _ = c ⊴ₗ 𝟙 (F.obj n).1 ≫ (μₗ F c n).1
        rw [actionHomRight_id]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      · change (μₗ F c n).2 ≫ hz₂.from_ _ ≫ hz₂.to_ _ =
          c ⊴ₗ (hz₂.from_ _ ≫ hz₂.to_ _) ≫ (μₗ F c n).2
        rw [actionHomRight_comp, ← Category.assoc, Category.assoc (c ⊴ₗ _)]
        exact eq_of_factor_isZero hz₂ (hact c) _ _ _ _)
  by_cases ha0 : a = 0
  · refine Or.inl fun m₁ => ?_
    let n := F.objPreimage (m₁, (F.obj z).2)
    let i := F.objObjPreimageIso (m₁, (F.obj z).2)
    have h0 : ν n = hz.from_ n ≫ hz.to_ n := by
      rw [ha n, ha0, zero_smul, hz.eq_of_src (hz.to_ n) 0, comp_zero]
    have h1 : 𝟙 (F.obj n).1 = (F.map (hz.from_ n)).1 ≫ (F.map (hz.to_ n)).1 := by
      have h := congrArg Prod.fst (congrArg (fun f => F.map f) h0)
      simp only [hν, F.map_comp] at h
      exact h
    have h2 : IsZero (F.obj n).1 := hz₁.of_iso
      ⟨(F.map (hz.from_ n)).1, (F.map (hz.to_ n)).1, h1.symm, hz₁.eq_of_src _ _⟩
    exact h2.of_iso ((CategoryTheory.Prod.fst M₁ M₂).mapIso i).symm
  · have ha1 : a = 1 := by
      obtain ⟨m, hm⟩ := not_forall.1 hne
      have h : ν m ≫ ν m = ν m := F.map_injective <| by
        rw [F.map_comp, hν]
        refine Prod.hom_ext (Category.comp_id _) ?_
        change (hz₂.from_ _ ≫ hz₂.to_ _) ≫ hz₂.from_ _ ≫ hz₂.to_ _ = _
        rw [Category.assoc]
        exact eq_of_factor_isZero hz₂ hz₂ _ _ _ _
      rw [ha m, Linear.smul_comp, Category.id_comp, smul_smul] at h
      by_contra h1
      have h' : (a * a - a) • 𝟙 m = 0 := by rw [sub_smul, h, sub_self]
      rcases smul_eq_zero.1 h' with h'' | h''
      · exact h1 (mul_left_cancel₀ ha0 (by rw [mul_one]; exact sub_eq_zero.1 h''))
      · exact hm ((IsZero.iff_id_eq_zero m).2 h'')
    refine Or.inr fun m₂ => ?_
    let n := F.objPreimage ((F.obj z).1, m₂)
    let i := F.objObjPreimageIso ((F.obj z).1, m₂)
    have h1 : hz₂.from_ (F.obj n).2 ≫ hz₂.to_ (F.obj n).2 = 𝟙 (F.obj n).2 := by
      have h := congrArg Prod.snd (hν n)
      rw [ha n, ha1, one_smul, F.map_id] at h
      exact h.symm
    have h2 : IsZero (F.obj n).2 := hz₂.of_iso ⟨_, _, h1, hz₂.eq_of_src _ _⟩
    exact h2.of_iso ((CategoryTheory.Prod.snd M₁ M₂).mapIso i).symm

end Split

section Lift

variable {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- The action on the category with the objects of `M` raised to a larger universe. -/
@[instance_reducible]
def liftAction :
    MonoidalLeftAction C (InducedCategory M (ULift.down.{u₃, u₂} (α := M))) where
  actionObj c x := ⟨c ⊙ₗ x.down⟩
  actionHomLeft f x := InducedCategory.homMk (f ⊵ₗ x.down)
  actionHomRight c _ _ f := InducedCategory.homMk (c ⊴ₗ f.hom)
  actionHom f h := InducedCategory.homMk (f ⊙ₗₘ h.hom)
  actionAssocIso c c' x := InducedCategory.isoMk (αₗ c c' x.down)
  actionUnitIso x := InducedCategory.isoMk (λₗ x.down)
  actionHom_def f h := InducedCategory.hom_ext (actionHom_def f h.hom)
  actionHomRight_id c x := InducedCategory.hom_ext (actionHomRight_id c x.down)
  id_actionHomLeft c x := InducedCategory.hom_ext (id_actionHomLeft c x.down)
  actionHom_comp f₁ f₂ h₁ h₂ := InducedCategory.hom_ext (actionHom_comp f₁ f₂ h₁.hom h₂.hom)
  actionAssocIso_hom_naturality f f' h :=
    InducedCategory.hom_ext (actionAssocIso_hom_naturality f f' h.hom)
  actionUnitIso_hom_naturality h := InducedCategory.hom_ext (actionUnitIso_hom_naturality h.hom)
  whiskerLeft_actionHomLeft c _ _ f x :=
    InducedCategory.hom_ext (whiskerLeft_actionHomLeft c f x.down)
  whiskerRight_actionHomLeft c f x :=
    InducedCategory.hom_ext (whiskerRight_actionHomLeft c f x.down)
  associator_actionHom c₁ c₂ c₃ x :=
    InducedCategory.hom_ext (associator_actionHom c₁ c₂ c₃ x.down)
  leftUnitor_actionHom c x := InducedCategory.hom_ext (leftUnitor_actionHom c x.down)
  rightUnitor_actionHom c x := InducedCategory.hom_ext (rightUnitor_actionHom c x.down)

attribute [local instance] liftAction

/-- Forgetting the larger universe is a module functor, with identities as structure
morphisms. -/
@[instance_reducible]
def liftLeftLinear : (inducedFunctor (ULift.down.{u₃, u₂} (α := M))).LeftLinear C where
  μₗ c x := 𝟙 (c ⊙ₗ x.down)
  δₗ c x := 𝟙 (c ⊙ₗ x.down)
  μₗ_naturality_left f x := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_naturality_right c _ _ h := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_associativity c c' x := by
    change 𝟙 ((c ⊗ c') ⊙ₗ x.down) ≫ (αₗ c c' x.down).hom =
      (αₗ c c' x.down).hom ≫ c ⊴ₗ 𝟙 (c' ⊙ₗ x.down) ≫ 𝟙 (c ⊙ₗ c' ⊙ₗ x.down)
    simp
  μₗ_unitality x := (Category.id_comp _).symm
  δₗ_naturality_left f x := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_naturality_right c _ _ h := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_associativity c c' x := by
    change 𝟙 ((c ⊗ c') ⊙ₗ x.down) ≫ (αₗ c c' x.down).hom =
      (αₗ c c' x.down).hom ≫ 𝟙 (c ⊙ₗ c' ⊙ₗ x.down) ≫ c ⊴ₗ 𝟙 (c' ⊙ₗ x.down)
    simp
  δₗ_unitality_inv x := (Category.comp_id _).symm
  μₗ_comp_δₗ c x := Category.comp_id _
  δₗ_comp_μₗ c x := Category.comp_id _

end Lift

attribute [local instance] liftAction

section Exact

variable [IsFusion k C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [IsExactModuleCategory k C M] [IsTensor k (ModuleEnd k C M)ᴹᵒᵖ]

/-- An exact module category over a fusion category whose dual category, with the opposite
tensor product, is a tensor category is finite, semisimple and indecomposable: the endomorphisms
of its identity module functor are scalars. -/
theorem indecomposable_of_isExactModuleCategory :
    IsFiniteAbelian k M ∧ IsSemisimple M ∧ IsIndecomposableModuleCategory C M := by
  have hss : IsSemisimple M := Ostrik.isSemisimple_of_isExactModuleCategory k C M
  have hfin : IsFiniteAbelian k M := IsExactModuleCategory.isFiniteAbelian (C := C) M
  let _ := IsLocallyFinite.toAbelian k M
  have hunit := Ostrik.bijective_algebraMap_end_unit_moduleEnd k (C := C) (M := M)
  refine ⟨hfin, hss, isIndecomposableModuleCategory_of_bijective (k := k) (fun hall => ?_)
    fun ν hnat hν => ?_⟩
  · refine one_ne_zero (α := k) (hunit.1 ?_)
    refine ModuleEnd.hom_ext fun n => ?_
    exact (hall n).eq_of_src _ _
  · obtain ⟨a, ha⟩ := hunit.2 (⟨⟨ν, fun _ _ f => hnat f⟩, fun c n =>
      (Category.id_comp _).trans ((hν c n).symm.trans (Category.comp_id _).symm)⟩ :
      End (𝟙_ (ModuleEnd k C M)))
    refine ⟨a, fun n => ?_⟩
    have h1 := congrArg (fun f : End (𝟙_ (ModuleEnd k C M)) => (ModuleEnd.natTrans f).app n) ha
    rw [Algebra.algebraMap_eq_smul_one] at h1
    exact h1.symm

end Exact

variable [IsFusion k C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsFusion k D]

omit [IsFusion k D] in
/-- **The module category of a Morita equivalence of fusion categories.** A fusion category `D`
that is categorically Morita equivalent to a fusion category `C` is, with the reversed tensor
product, the dual category of a semisimple finite indecomposable module category over `C`. -/
theorem exists_indecomposable_of_isMoritaEquivalent (h : IsMoritaEquivalent k C D) :
    ∃ (M : Type max u₁ v₁) (_ : Category.{v₁} M) (_ : Preadditive M) (_ : Linear k M)
      (_ : MonoidalLeftAction C M) (_ : IsModuleCategory k C M),
      IsFiniteAbelian k M ∧ IsSemisimple M ∧ IsIndecomposableModuleCategory C M ∧
        IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ := by
  obtain ⟨-, hD, M₀, _, _, _, _, _, he⟩ := h
  let M := InducedCategory M₀ (ULift.down.{v₁, u₁} (α := M₀))
  let F : M ⥤ M₀ := inducedFunctor _
  have : F.EssSurj := ⟨fun X => ⟨⟨X⟩, ⟨Iso.refl X⟩⟩⟩
  have : F.IsEquivalence := { }
  have : F.LeftLinear C := liftLeftLinear
  have : IsExactModuleCategory k C M := IsExactModuleCategory.of_equivalence F
  have hDM : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ :=
    he.trans (isTensorEquivalent_mop_moduleEnd_of_equivalence F)
  have : IsTensor k (ModuleEnd k C M)ᴹᵒᵖ := hDM.isTensor_iff.1 hD
  obtain ⟨hfin, hss, hind⟩ := indecomposable_of_isExactModuleCategory (k := k) (C := C) M
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hfin, hss, hind, hDM⟩

end TensorCat.MoritaCentre
