/-
The tensor product over a commutative algebra, for left and for right modules.
-/
import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.TensorCat.Gauging.DeEquivFusion
import Canon.Lemmas.TensorCat.Gauging.DeEquivTensor
import Canon.TensorCat.RightModule.Monoidal

/-!
# Left and right modules over a commutative algebra

A commutative algebra `A` of a braided category acts from the left on a right module `M` by
`A ⊗ M → M ⊗ A → M`, the braiding followed by the action, and every left module comes from a right
one in this way. So the right modules are the left modules. When the category has coequalizers that
the tensor product preserves, both have a tensor product over `A`, and it is the same one. The
de-equivariantization of a braided fusion category, defined with left modules, is therefore the
category of right modules as well.

## Main definitions

* `TensorCat.RightMod.toLeft A`, `TensorCat.RightMod.ofLeft A`: right modules as left modules, and
  left modules as right modules.

## Main results

* `TensorCat.RightMod.isEquivalence_toLeft`: they are an equivalence of categories.
* `TensorCat.RightMod.exists_monoidal_toLeft`: the equivalence is monoidal.
* `TensorCat.exists_monoidal_toLeft_deEquivAlgebra`: the de-equivariantization in terms of right
  modules.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedCategory Limits Functor

universe v w u

variable {D : Type u} [Category.{w} D] [MonoidalCategory D] [BraidedCategory D]

namespace RightMod

open scoped MonObj

section Equivalence

variable (A : D) [MonObj A] [IsCommMonObj A]

/-- A right module over a commutative algebra as a left one, with the action
`A ⊗ M → M ⊗ A → M`. -/
abbrev toLeft : RightMod A ⥤ Mod D A where
  obj M :=
    letI : ModObj A M.X :=
      { smul := (β_ A M.X).hom ≫ M.act
        one_smul := lact_one M
        mul_smul := lact_mul M }
    ⟨M.X⟩
  map f := Mod.Hom.mk' f.1 (hom_lact f)

/-- A left module over a commutative algebra as a right one, with the action
`M ⊗ A → A ⊗ M → M` through the inverse of the braiding. -/
def ofLeft : Mod D A ⥤ RightMod A where
  obj M :=
    { X := M.X
      act := (β_ A M.X).inv ≫ γ[A, M.X]
      act_one := by
        rw [← Category.assoc, braiding_inv_naturality_right, Category.assoc,
          ModObj.one_smul_self, Iso.inv_comp_eq]
        simp
      act_mul := by
        have h := ModObj.mul_smul_self A M.X
        have h' : (β_ A A).inv ▷ M.X ≫ μ ▷ M.X ≫ γ[A, M.X] = μ ▷ M.X ≫ γ[A, M.X] := by
          rw [← Category.assoc, ← comp_whiskerRight, Iso.inv_comp_eq (β_ A A) |>.2
            (IsCommMonObj.mul_comm A).symm]
        rw [← Category.assoc, braiding_inv_naturality_right, Category.assoc, h, comp_whiskerRight,
          Category.assoc, braiding_inv_naturality_left_assoc, braiding_tensor_left_inv,
          braiding_tensor_right_inv]
        simp only [Category.assoc]
        rw [← h, h'] }
  map {M N} f := ⟨f.hom, by
    have h : γ[A, M.X] ≫ f.hom = A ◁ f.hom ≫ γ[A, N.X] := IsModHom.smul_hom
    change ((β_ A M.X).inv ≫ γ[A, M.X]) ≫ f.hom = f.hom ▷ A ≫ (β_ A N.X).inv ≫ γ[A, N.X]
    rw [Category.assoc, h, braiding_inv_naturality_left_assoc]⟩

/-- Right modules and left modules over a commutative algebra are equivalent. -/
instance isEquivalence_toLeft : (toLeft A).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (toLeft A) (ofLeft A)
    (NatIso.ofComponents
      (fun M => isoMk (N := (ofLeft A).obj ((toLeft A).obj M)) (Iso.refl M.X) (by
        change M.act ≫ 𝟙 _ = 𝟙 M.X ▷ A ≫ (β_ A M.X).inv ≫ (β_ A M.X).hom ≫ M.act
        simp))
      fun f => hom_ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm))
    (NatIso.ofComponents (fun M =>
      { hom := Mod.Hom.mk' (𝟙 M.X) (by
          change ((β_ A M.X).hom ≫ (β_ A M.X).inv ≫ γ[A, M.X]) ≫ 𝟙 M.X = A ◁ 𝟙 M.X ≫ γ[A, M.X]
          simp)
        inv := Mod.Hom.mk' (𝟙 M.X) (by
          change γ[A, M.X] ≫ 𝟙 M.X = A ◁ 𝟙 M.X ≫ (β_ A M.X).hom ≫ (β_ A M.X).inv ≫ γ[A, M.X]
          simp)
        hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
        inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
      fun f => Mod.hom_ext _ _ ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm))
    ).isEquivalence_functor

/-- Restriction along an endomorphism `f` of the algebra is, for right modules, the action
precomposed with `f`. -/
theorem ofLeft_comap_toLeft_act (f : A ⟶ A) [IsMonHom f] (M : RightMod A) :
    ((ofLeft A).obj ((Mod.comap f).obj ((toLeft A).obj M))).act = M.X ◁ f ≫ M.act := by
  change (β_ A M.X).inv ≫ f ▷ M.X ≫ (β_ A M.X).hom ≫ M.act = _
  simp

end Equivalence

section Monoidal

variable {A : D} [MonObj A] [IsCommMonObj A] [HasCoequalizers D]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {m : MonoidalCategory (Mod D A)} {L : (Mod.forget (D := D) A).LaxMonoidal}

/-- The algebra acts from the left on a tensor product of right modules through the first
factor. -/
theorem tensorπ_lact (M N : RightMod A) :
    A ◁ tensorπ M N ≫ (β_ A (M ⊗ N).X).hom ≫ (M ⊗ N).act =
      (α_ A M.X N.X).inv ≫ ((β_ A M.X).hom ≫ M.act) ▷ N.X ≫ tensorπ M N := by
  refine (congrArg (_ ≫ ·) (tensor_actLeft M N).symm).trans ?_
  exact Bimod.TensorBimod.whiskerLeft_π_actLeft M.toBimod N.toBimod

/-- A left module with a coequalizer `M ⊗ N → T` of the two actions is the tensor product of the
right modules `M` and `N`. -/
theorem exists_iso_of_isColimit {M N : RightMod A} {T : Mod D A} (p : M.X ⊗ N.X ⟶ T.X)
    (hl : A ◁ p ≫ γ[A, T.X] = (α_ A M.X N.X).inv ≫ ((β_ A M.X).hom ≫ M.act) ▷ N.X ≫ p)
    {r : M.X ⊗ A ⟶ M.X} (hr : r = M.act)
    (w : r ▷ N.X ≫ p = ((α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act)) ≫ p)
    (hc : IsColimit (Cofork.ofπ p w)) :
    ∃ e : T ≅ (toLeft A).obj (M ⊗ N), p ≫ e.hom.hom = tensorπ M N := by
  subst hr
  have w' : M.act ▷ N.X ≫ p = (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ p :=
    w.trans (Category.assoc _ _ _)
  obtain ⟨f, hf⟩ : ∃ f : T.X ⟶ (M ⊗ N).X, p ≫ f = tensorπ M N :=
    ⟨Cofork.IsColimit.desc hc (tensorπ M N) ((tensorπ_condition M N).trans
      (Category.assoc _ _ _).symm), Cofork.IsColimit.π_desc' hc _ _⟩
  have hp : Epi p := ⟨fun a b h => Cofork.IsColimit.hom_ext hc h⟩
  have h1 : f ≫ tensorDesc p w' = 𝟙 _ := by
    rw [← cancel_epi p, reassoc_of% hf, tensorπ_desc, Category.comp_id]
  have h2 : tensorDesc p w' ≫ f = 𝟙 _ := by
    rw [← cancel_epi (tensorπ M N), tensorπ_desc_assoc, hf, Category.comp_id]
  have ha : γ[A, T.X] ≫ f = A ◁ f ≫ (β_ A (M ⊗ N).X).hom ≫ (M ⊗ N).act := by
    have : Epi (A ◁ p) := inferInstanceAs (Epi ((tensorLeft A).map p))
    rw [← cancel_epi (A ◁ p), ← MonoidalCategory.whiskerLeft_comp_assoc, hf, tensorπ_lact,
      reassoc_of% hl, hf]
  have hb : ((β_ A (M ⊗ N).X).hom ≫ (M ⊗ N).act) ≫ tensorDesc p w' =
      A ◁ tensorDesc p w' ≫ γ[A, T.X] := by
    rw [← Category.comp_id γ[A, T.X], ← h1, reassoc_of% ha,
      ← MonoidalCategory.whiskerLeft_comp_assoc, h2, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Category.assoc]
  exact ⟨⟨Mod.Hom.mk' f ha, Mod.Hom.mk' (tensorDesc p w') hb, Mod.hom_ext _ _ h1,
    Mod.hom_ext _ _ h2⟩, hf⟩

/-- The tensor product over `A` of two right modules, taken as left modules, is their tensor product
as right modules. -/
theorem exists_iso (h : IsTensorOver A m L) (M N : RightMod A) :
    ∃ e : (toLeft A).obj M ⊗ (toLeft A).obj N ≅ (toLeft A).obj (M ⊗ N),
      L.μ ((toLeft A).obj M) ((toLeft A).obj N) ≫ e.hom.hom = tensorπ M N := by
  obtain ⟨w, ⟨hc⟩⟩ := h.2.2 ((toLeft A).obj M) ((toLeft A).obj N)
  exact exists_iso_of_isColimit (L.μ ((toLeft A).obj M) ((toLeft A).obj N)) (h.2.1 _ _)
    ((β_ A M.X).inv_hom_id_assoc M.act) w hc

/-- **Left and right modules over a commutative algebra have the same tensor product.** The functor
that takes a right module to the left module on the same object is monoidal, and its tensor
comparison carries the projection `M ⊗ N → M ⊗_A N` of left modules to the one of right modules. -/
theorem exists_monoidal_toLeft (h : IsTensorOver A m L) :
    ∃ F : (toLeft A).Monoidal, ∀ M N : RightMod A,
      L.μ ((toLeft A).obj M) ((toLeft A).obj N) ≫ (F.μ M N).hom = tensorπ M N := by
  choose e he using exists_iso h
  obtain ⟨u, hu⟩ := h.1
  obtain ⟨p, hp⟩ : ∃ p : ∀ X Y : Mod D A, X.X ⊗ Y.X ⟶ (X ⊗ Y).X, p = fun X Y => L.μ X Y := ⟨_, rfl⟩
  have he' (M N : RightMod A) : p ((toLeft A).obj M) ((toLeft A).obj N) ≫ (e M N).hom.hom =
      tensorπ M N := hp ▸ he M N
  have hepi (X Y : Mod D A) : Epi (p X Y) := by
    obtain ⟨_, ⟨hc⟩⟩ := h.2.2 X Y
    exact ⟨fun a b h => Cofork.IsColimit.hom_ext hc (by subst hp; exact h)⟩
  have hassoc (X Y Z : Mod D A) : p X Y ▷ Z.X ≫ p (X ⊗ Y) Z ≫ (α_ X Y Z).hom.hom =
      (α_ X.X Y.X Z.X).hom ≫ X.X ◁ p Y Z ≫ p X (Y ⊗ Z) := hp ▸ L.associativity X Y Z
  have hleft {X Y : Mod D A} (f : X ⟶ Y) (Z : Mod D A) :
      p X Z ≫ (f ▷ Z).hom = f.hom ▷ Z.X ≫ p Y Z := hp ▸ (L.μ_natural_left f Z).symm
  have hright (X : Mod D A) {Y Z : Mod D A} (f : Y ⟶ Z) :
      p X Y ≫ (X ◁ f).hom = X.X ◁ f.hom ≫ p X Z := hp ▸ (L.μ_natural_right X f).symm
  obtain ⟨ε, hε⟩ : ∃ ε : 𝟙_ D ⟶ (𝟙_ (Mod D A)).X, ε = L.ε := ⟨_, rfl⟩
  have hl (X : Mod D A) : (λ_ X).inv.hom = (λ_ X.X).inv ≫ ε ▷ X.X ≫ p (𝟙_ _) X :=
    hε ▸ hp ▸ (LaxMonoidal.left_unitality_inv (Mod.forget A) X).symm
  have hr (X : Mod D A) : (ρ_ X).inv.hom = (ρ_ X.X).inv ≫ X.X ◁ ε ≫ p X (𝟙_ _) :=
    hε ▸ hp ▸ (LaxMonoidal.right_unitality_inv (Mod.forget A) X).symm
  have hu1 : A ◁ 𝟙 A ≫ (β_ A A).hom ≫ μ[A] = μ[A] := by
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, IsCommMonObj.mul_comm]
  let v : Mod.regular A ≅ (toLeft A).obj (𝟙_ (RightMod A)) :=
    { hom := Mod.Hom.mk' (𝟙 A) ((Category.comp_id _).trans hu1.symm)
      inv := Mod.Hom.mk' (𝟙 A) ((Category.comp_id _).trans ((IsCommMonObj.mul_comm A).trans
        ((congrArg (· ≫ μ[A]) (MonoidalCategory.whiskerLeft_id A A)).trans
          (Category.id_comp _)).symm))
      hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
      inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) }
  have hv : ε ≫ (u.inv ≫ v.hom).hom = η[A] :=
    (congrArg (· ≫ (u.inv ≫ v.hom).hom) (hε.trans hu)).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (η[A] ≫ ·) (congrArg Mod.Hom.hom (u.hom_inv_id_assoc v.hom))).trans
        (Category.comp_id _)
  let G : (toLeft A).CoreMonoidal :=
    { εIso := u.symm ≪≫ v
      μIso := e
      μIso_hom_natural_left {M N} f K := Mod.hom_ext _ _ (by
        rw [← cancel_epi (p _ _)]
        change p _ _ ≫ ((toLeft A).map f ▷ _).hom ≫ (e N K).hom.hom =
          p _ _ ≫ (e M K).hom.hom ≫ (f ▷ K).1
        rw [reassoc_of% hleft, he', reassoc_of% he', tensorπ_whiskerRight]
        rfl)
      μIso_hom_natural_right {M N} K f := Mod.hom_ext _ _ (by
        rw [← cancel_epi (p _ _)]
        change p _ _ ≫ (_ ◁ (toLeft A).map f).hom ≫ (e K N).hom.hom =
          p _ _ ≫ (e K M).hom.hom ≫ (K ◁ f).1
        rw [reassoc_of% hright, he', reassoc_of% he', tensorπ_whiskerLeft]
        rfl)
      associativity M N K := Mod.hom_ext _ _ (by
        let F := (toLeft A).obj
        have : Epi (p (F M) (F N) ▷ K.X) := inferInstanceAs (Epi ((tensorRight K.X).map (p _ _)))
        rw [← cancel_epi (p _ _), ← cancel_epi (p (F M) (F N) ▷ K.X)]
        have h1 : p (F M) (F N) ▷ (F K).X ≫ p (F M ⊗ F N) (F K) ≫ ((e M N).hom ▷ F K).hom ≫
            (e (M ⊗ N) K).hom.hom ≫ (α_ M N K).hom.1 =
            tensorπ M N ▷ K.X ≫ tensorπ (M ⊗ N) K ≫ (α_ M N K).hom.1 := by
          rw [reassoc_of% hleft, ← comp_whiskerRight_assoc, he', reassoc_of% he']
        have h2 : p (F M) (F N) ▷ (F K).X ≫ p (F M ⊗ F N) (F K) ≫ (α_ (F M) (F N) (F K)).hom.hom ≫
            (F M ◁ (e N K).hom).hom ≫ (e M (N ⊗ K)).hom.hom =
            (α_ M.X N.X K.X).hom ≫ M.X ◁ tensorπ N K ≫ tensorπ M (N ⊗ K) := by
          rw [reassoc_of% hassoc, reassoc_of% hright, ← MonoidalCategory.whiskerLeft_comp_assoc,
            he', he']
        exact h1.trans ((tensorπ_associator M N K).trans h2.symm))
      left_unitality M := ((Iso.inv_comp_eq_id _).1 (Mod.hom_ext _ _ (by
        let F := (toLeft A).obj
        have h1 : (λ_ (F M)).inv.hom ≫ ((u.inv ≫ v.hom) ▷ F M).hom ≫ (e (𝟙_ _) M).hom.hom ≫
            (λ_ M).hom.1 = (λ_ M.X).inv ≫ η[A] ▷ M.X ≫ (β_ A M.X).hom ≫ M.act := by
          rw [hl, Category.assoc, Category.assoc, reassoc_of% hleft, ← comp_whiskerRight_assoc, hv,
            reassoc_of% he', tensorπ_leftUnitor]
          rfl
        exact h1.trans
          ((Iso.inv_comp_eq _).2 ((lact_one M).trans (Category.comp_id _).symm))))).symm
      right_unitality M := ((Iso.inv_comp_eq_id _).1 (Mod.hom_ext _ _ (by
        let F := (toLeft A).obj
        have h1 : (ρ_ (F M)).inv.hom ≫ (F M ◁ (u.inv ≫ v.hom)).hom ≫ (e M (𝟙_ _)).hom.hom ≫
            (ρ_ M).hom.1 = (ρ_ M.X).inv ≫ M.X ◁ η[A] ≫ M.act := by
          rw [hr, Category.assoc, Category.assoc, reassoc_of% hright,
            ← MonoidalCategory.whiskerLeft_comp_assoc, hv, reassoc_of% he', tensorπ_rightUnitor]
          rfl
        exact h1.trans ((Iso.inv_comp_eq _).2 (M.act_one.trans (Category.comp_id _).symm))))).symm }
  exact ⟨G.toMonoidal, he⟩

end Monoidal

end RightMod

section DeEquivariantization

variable {k : Type v} [Field k] {G : Type v} [Group G] [Finite G] {D : Type u} [Category.{w} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] {ι : Rep.FinDim k G ⥤ D}
  [ι.Braided]

/-- The functions on the group form a commutative algebra of `D`. -/
theorem isCommMonObj_functionAlgebra (hι : IsTensorFunctor k ι) :
    IsCommMonObj (deEquivAlgebra ι).X :=
  Gauging.braidedViaCenter_eq ι ▸ Gauging.isCommMonObj_ofBraided ι

/-- **The de-equivariantization in terms of right modules.** Let `D` be a braided fusion category
with a braided tensor functor `ι` from the representations of a finite group `G`, and let `A` be the
algebra of functions on `G` in `D`. The left `A`-modules with the tensor product over `A` are
monoidally equivalent to the right `A`-modules with theirs, over the identities of the underlying
objects, and the action of `g` on a right module precomposes the action of `A` with the right
translation by `g⁻¹`. -/
theorem exists_monoidal_toLeft_deEquivAlgebra [IsFusion k D] [IsIdempotentComplete D]
    (hι : IsTensorFunctor k ι) :
    letI := deEquivTensorCategory ι
    haveI := isCommMonObj_functionAlgebra hι
    haveI := IsMultitensor.hasCoequalizers k D
    haveI := IsMultitensor.preservesColimits_tensorLeft k (C := D)
    haveI := IsMultitensor.preservesColimits_tensorRight k (C := D)
    ∃ F : (RightMod.toLeft (deEquivAlgebra ι).X).Monoidal,
      (∀ M N : RightMod (deEquivAlgebra ι).X,
        (deEquivProjection ι).μ ((RightMod.toLeft _).obj M) ((RightMod.toLeft _).obj N) ≫
          (F.μ M N).hom = RightMod.tensorπ M N) ∧
      ∀ (g : G) (M : RightMod (deEquivAlgebra ι).X),
        ((RightMod.ofLeft _).obj ((deEquivTranslationFunctor ι g).obj
          ((RightMod.toLeft _).obj M))).act = M.X ◁ (deEquivTranslation ι g⁻¹).hom ≫ M.act := by
  have := isCommMonObj_functionAlgebra hι
  have := IsMultitensor.hasCoequalizers k D
  have := IsMultitensor.preservesColimits_tensorLeft k (C := D)
  have := IsMultitensor.preservesColimits_tensorRight k (C := D)
  obtain ⟨F, hF⟩ := RightMod.exists_monoidal_toLeft (isTensorOver_deEquivTensorCategory hι)
  exact ⟨F, hF, fun g M => RightMod.ofLeft_comap_toLeft_act _ _ M⟩

end DeEquivariantization

end TensorCat
