import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.Suspension.ModLinear
import Canon.Lemmas.TensorCat.TrivialAction
import Canon.Lemmas.TensorCat.ZeroCat

/-!
# Direct sums of finite semisimple module categories

The product of two finite semisimple module categories, acted on coordinatewise, is their direct
sum in the bicategory of finite semisimple module categories, and the zero category is a zero
object there.

* `CategoryTheory.SemisimpleModuleCat.prodObj`: the product.
* `CategoryTheory.SemisimpleModuleCat.binaryDirectSum`: it is a direct sum.
* `CategoryTheory.SemisimpleModuleCat.hasFiniteDirectSums`: the bicategory has finite direct
  sums, granted local linearity and biproducts of module functors.
-/

universe v u w v₁ u₁

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Bicategory
open scoped MonoidalRightAction

namespace CategoryTheory.SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  (M N : SemisimpleModuleCat.{v, u} k A)

/-- The product of two module categories is preadditive coordinatewise. -/
@[reducible]
def prodPreadditive : Preadditive (M.carrier × N.carrier) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ f f' g := Prod.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
    (Preadditive.add_comp _ _ _ f.2 f'.2 g.2)
  comp_add _ _ _ f g g' := Prod.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)
    (Preadditive.comp_add _ _ _ f.2 g.2 g'.2)

attribute [local instance] prodPreadditive

/-- The product of two module categories is linear coordinatewise. -/
@[reducible]
def prodLinear : Linear k (M.carrier × N.carrier) where
  homModule X Y := inferInstanceAs (Module k ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  smul_comp _ _ _ r f g := Prod.ext (Linear.smul_comp _ _ _ r f.1 g.1)
    (Linear.smul_comp _ _ _ r f.2 g.2)
  comp_smul _ _ _ f r g := Prod.ext (Linear.comp_smul _ _ _ f.1 r g.1)
    (Linear.comp_smul _ _ _ f.2 r g.2)

attribute [local instance] prodLinear

/-- The coordinatewise action on the product of two module categories. -/
@[reducible]
def prodAction : MonoidalRightAction A (M.carrier × N.carrier) where
  actionObj X a := (X.1 ⊙ᵣ a, X.2 ⊙ᵣ a)
  actionHomLeft f a := (f.1 ⊵ᵣ a, f.2 ⊵ᵣ a)
  actionHomRight X _ _ g := (X.1 ⊴ᵣ g, X.2 ⊴ᵣ g)
  actionHom f g := (f.1 ⊙ᵣₘ g, f.2 ⊙ᵣₘ g)
  actionAssocIso X a b := Iso.prod (αᵣ X.1 a b) (αᵣ X.2 a b)
  actionUnitIso X := Iso.prod (ρᵣ X.1) (ρᵣ X.2)
  actionHom_def f g := Prod.ext (MonoidalRightAction.actionHom_def f.1 g)
    (MonoidalRightAction.actionHom_def f.2 g)
  actionHomRight_id _ _ := Prod.ext (MonoidalRightAction.actionHomRight_id _ _)
    (MonoidalRightAction.actionHomRight_id _ _)
  id_actionHomLeft _ _ := Prod.ext (MonoidalRightAction.id_actionHomLeft _ _)
    (MonoidalRightAction.id_actionHomLeft _ _)
  actionHom_comp _ _ _ _ := Prod.ext (MonoidalRightAction.actionHom_comp ..)
    (MonoidalRightAction.actionHom_comp ..)
  actionAssocIso_hom_naturality f g h :=
    Prod.ext (MonoidalRightAction.actionAssocIso_hom_naturality f.1 g h)
      (MonoidalRightAction.actionAssocIso_hom_naturality f.2 g h)
  actionUnitIso_hom_naturality f := Prod.ext (MonoidalRightAction.actionUnitIso_hom_naturality f.1)
    (MonoidalRightAction.actionUnitIso_hom_naturality f.2)
  actionHom_associator _ _ _ _ := Prod.ext (MonoidalRightAction.actionHom_associator ..)
    (MonoidalRightAction.actionHom_associator ..)
  actionHom_leftUnitor _ _ := Prod.ext (MonoidalRightAction.actionHom_leftUnitor ..)
    (MonoidalRightAction.actionHom_leftUnitor ..)
  actionHom_rightUnitor _ _ := Prod.ext (MonoidalRightAction.actionHom_rightUnitor ..)
    (MonoidalRightAction.actionHom_rightUnitor ..)

attribute [local instance] prodAction

/-- A finite semisimple module category has a zero object. -/
theorem hasZeroObject_carrier : Limits.HasZeroObject M.carrier := by
  let a : Abelian M.carrier := TensorCat.IsLocallyFinite.toAbelian k M.carrier
  infer_instance

/-- A finite semisimple module category has finite biproducts. -/
theorem hasFiniteBiproducts_carrier : HasFiniteBiproducts M.carrier :=
  TensorCat.IsLocallyFinite.hasFiniteBiproducts k M.carrier

/-- Every nonzero object receives a nonzero map from one of finitely many simple objects. -/
theorem exists_simple_family : ∃ (n : ℕ) (S : Fin n → M.carrier),
    ∀ X : M.carrier, 𝟙 X ≠ 0 → ∃ (i : Fin n) (f : S i ⟶ X), f ≠ 0 := by
  obtain ⟨n, S, -, hall⟩ := TensorCat.IsFiniteAbelian.finite_simples (k := k) (C := M.carrier)
  refine ⟨n, S, fun X hX => ?_⟩
  obtain ⟨l, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject X
  obtain ⟨j, hj⟩ : ∃ j, b.ι j ≠ 0 := by
    by_contra! h
    have h0 : 𝟙 b.pt = 0 := (IsBilimit.total hb).symm.trans
      (Finset.sum_eq_zero fun j _ => by rw [h j, comp_zero])
    exact hX (by rw [← e.hom_inv_id, ← Category.id_comp e.inv, h0, zero_comp, comp_zero])
  obtain ⟨i, ⟨f⟩⟩ := hall (T j) (hT j)
  exact ⟨i, f.inv ≫ b.ι j ≫ e.inv, by simpa [Preadditive.IsIso.comp_left_eq_zero] using hj⟩

open ZeroObject in
/-- The product of two finite semisimple module categories is finite abelian and semisimple. -/
theorem isFiniteAbelian_and_isSemisimple_prod :
    TensorCat.IsFiniteAbelian k (M.carrier × N.carrier) ∧
      TensorCat.IsSemisimple (M.carrier × N.carrier) := by
  have := hasFiniteBiproducts_carrier M
  have := hasFiniteBiproducts_carrier N
  have := hasZeroObject_carrier M
  have := hasZeroObject_carrier N
  have hicM := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
    (C := M.carrier)
  have hicN := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
    (C := N.carrier)
  have : HasFiniteBiproducts (M.carrier × N.carrier) := ⟨fun n => ⟨fun F => HasBiproduct.mk
    ⟨{  pt := (⨁ fun j => (F j).1, ⨁ fun j => (F j).2)
        π := fun j => (biproduct.π _ j, biproduct.π _ j)
        ι := fun j => (biproduct.ι (fun j => (F j).1) j, biproduct.ι (fun j => (F j).2) j)
        ι_π := fun j j' => by
          by_cases h : j = j'
          · subst h
            rw [dif_pos rfl]
            exact Prod.ext (biproduct.ι_π_self _ _) (biproduct.ι_π_self _ _)
          · rw [dif_neg h]
            exact Prod.ext (biproduct.ι_π_ne _ h) (biproduct.ι_π_ne _ h) },
      isBilimitOfTotal _ (Prod.ext (Prod.fst_sum.trans biproduct.total)
        (Prod.snd_sum.trans biproduct.total))⟩⟩⟩
  have : IsIdempotentComplete (M.carrier × N.carrier) := ⟨fun X e he => by
    obtain ⟨Z, i, p, h, h'⟩ := IsIdempotentComplete.idempotents_split X.1 e.1
      (congrArg (fun t : X ⟶ X => t.1) he)
    obtain ⟨W, j, q, g, g'⟩ := IsIdempotentComplete.idempotents_split X.2 e.2
      (congrArg (fun t : X ⟶ X => t.2) he)
    exact ⟨(Z, W), (i, j), (p, q), Prod.ext h g, Prod.ext h' g'⟩⟩
  have hreg : ∀ {X Y : M.carrier × N.carrier} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
    intro X Y f
    obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f.1
    obtain ⟨g', hg'⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f.2
    exact ⟨(g, g'), Prod.ext hg hg'⟩
  have hfin : ∀ X Y : M.carrier × N.carrier, Module.Finite k (X ⟶ Y) := fun X Y =>
    have : Module.Finite k (X.1 ⟶ Y.1) := TensorCat.IsLocallyFinite.finite_hom _ _
    have : Module.Finite k (X.2 ⟶ Y.2) := TensorCat.IsLocallyFinite.finite_hom _ _
    inferInstanceAs (Module.Finite k ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  obtain ⟨n, S, hS⟩ := exists_simple_family M
  obtain ⟨m, T, hT⟩ := exists_simple_family N
  refine ⟨SemisimpleAbelian.isFiniteAbelian_of_regular k hreg hfin
    (Sum.elim (fun i => (S i, (0 : N.carrier))) fun j => ((0 : M.carrier), T j)) fun X hX => ?_,
    SemisimpleAbelian.isSemisimple_of_regular k hreg fun X => hfin X X⟩
  by_cases h : 𝟙 X.1 = 0
  · obtain ⟨j, f, hf⟩ := hT X.2 fun h' => hX (Prod.ext h h')
    exact ⟨.inr j, (0, f), fun h0 => hf (congrArg (fun t : _ ⟶ X => t.2) h0)⟩
  · obtain ⟨i, f, hf⟩ := hS X.1 h
    exact ⟨.inl i, (f, 0), fun h0 => hf (congrArg (fun t : _ ⟶ X => t.1) h0)⟩

/-- The product of two finite semisimple module categories. -/
abbrev prodObj : SemisimpleModuleCat.{v, u} k A where
  carrier := M.carrier × N.carrier
  isFiniteAbelian := (isFiniteAbelian_and_isSemisimple_prod M N).1
  isSemisimple := (isFiniteAbelian_and_isSemisimple_prod M N).2
  isLinearRightAction :=
    { add_actionHomLeft := fun f g a => Prod.ext
        (IsLinearRightAction.add_actionHomLeft (k := k) f.1 g.1 a)
        (IsLinearRightAction.add_actionHomLeft (k := k) f.2 g.2 a)
      smul_actionHomLeft := fun c _ _ f a => Prod.ext
        (IsLinearRightAction.smul_actionHomLeft c f.1 a)
        (IsLinearRightAction.smul_actionHomLeft c f.2 a)
      actionHomRight_add := fun X _ _ f g => Prod.ext
        (IsLinearRightAction.actionHomRight_add (k := k) X.1 f g)
        (IsLinearRightAction.actionHomRight_add (k := k) X.2 f g)
      actionHomRight_smul := fun c X _ _ f => Prod.ext
        (IsLinearRightAction.actionHomRight_smul c X.1 f)
        (IsLinearRightAction.actionHomRight_smul c X.2 f) }

/-- The action carries zero objects to zero objects. -/
theorem isZero_actionObj {M : SemisimpleModuleCat.{v, u} k A} {X : M.carrier} (h : IsZero X)
    (a : A) : IsZero (X ⊙ᵣ a) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  have h0 : (0 : X ⟶ X) ⊵ᵣ a = 0 := by
    simpa using IsLinearRightAction.smul_actionHomLeft (k := k) (A := A) (0 : k) (0 : X ⟶ X) a
  rw [← MonoidalRightAction.id_actionHomLeft a X, h.eq_of_src (𝟙 X) 0, h0]

attribute [local instance] HasZeroObject.zero'

/-- The inclusion of the first factor, as a functor. -/
noncomputable def inlFunctor : M.carrier ⥤ (prodObj M N).carrier :=
  haveI := hasZeroObject_carrier N
  { obj := fun X => (X, (0 : N.carrier))
    map := fun f => (f, 0)
    map_id := fun _ => Prod.ext rfl ((isZero_zero N.carrier).eq_of_src _ _)
    map_comp := fun _ _ => Prod.ext rfl ((isZero_zero N.carrier).eq_of_src _ _) }

/-- The inclusion of the first factor commutes with the actions. -/
noncomputable instance inlRightLinear : (inlFunctor M N).RightLinear A :=
  haveI := hasZeroObject_carrier N
  have hz : IsZero (0 : N.carrier) := isZero_zero _
  { μᵣ := fun X a => (𝟙 (X ⊙ᵣ a), 0)
    μᵣ_naturality_right := fun _ _ _ _ => Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm) (hz.eq_of_tgt _ _)
    μᵣ_naturality_left := fun _ _ => Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm) (hz.eq_of_tgt _ _)
    μᵣ_associativity := fun X a b => Prod.ext (by
      change 𝟙 _ ≫ (αᵣ X a b).hom = (αᵣ X a b).hom ≫ (𝟙 (X ⊙ᵣ a)) ⊵ᵣ b ≫ 𝟙 _
      simp) (hz.eq_of_tgt _ _)
    μᵣ_unitality := fun X => Prod.ext (Category.id_comp _).symm (hz.eq_of_tgt _ _)
    δᵣ := fun X a => (𝟙 (X ⊙ᵣ a), 0)
    δᵣ_naturality_right := fun _ _ _ _ => Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm) (hz.eq_of_src _ _)
    δᵣ_naturality_left := fun _ _ => Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm) (hz.eq_of_src _ _)
    δᵣ_associativity := fun X a b => Prod.ext (by
      change 𝟙 _ ≫ (αᵣ X a b).hom = (αᵣ X a b).hom ≫ 𝟙 _ ≫ (𝟙 (X ⊙ᵣ a)) ⊵ᵣ b
      simp) (hz.eq_of_src _ _)
    δᵣ_unitality_inv := fun X => Prod.ext (Category.comp_id _).symm
      ((isZero_zero N.carrier).eq_of_src _ _)
    μᵣ_comp_δᵣ := fun _ _ => Prod.ext (Category.comp_id _)
      ((isZero_actionObj hz _).eq_of_src _ _)
    δᵣ_comp_μᵣ := fun _ _ => Prod.ext (Category.comp_id _) (hz.eq_of_src _ _) }

/-- The inclusion of the second factor, as a functor. -/
noncomputable def inrFunctor : N.carrier ⥤ (prodObj M N).carrier :=
  haveI := hasZeroObject_carrier M
  { obj := fun X => ((0 : M.carrier), X)
    map := fun f => (0, f)
    map_id := fun _ => Prod.ext ((isZero_zero M.carrier).eq_of_src _ _) rfl
    map_comp := fun _ _ => Prod.ext ((isZero_zero M.carrier).eq_of_src _ _) rfl }

/-- The inclusion of the second factor commutes with the actions. -/
noncomputable instance inrRightLinear : (inrFunctor M N).RightLinear A :=
  haveI := hasZeroObject_carrier M
  have hz : IsZero (0 : M.carrier) := isZero_zero _
  { μᵣ := fun X a => (0, 𝟙 (X ⊙ᵣ a))
    μᵣ_naturality_right := fun _ _ _ _ => Prod.ext (hz.eq_of_tgt _ _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    μᵣ_naturality_left := fun _ _ => Prod.ext (hz.eq_of_tgt _ _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    μᵣ_associativity := fun X a b => Prod.ext (hz.eq_of_tgt _ _) (by
      change 𝟙 _ ≫ (αᵣ X a b).hom = (αᵣ X a b).hom ≫ (𝟙 (X ⊙ᵣ a)) ⊵ᵣ b ≫ 𝟙 _
      simp)
    μᵣ_unitality := fun X => Prod.ext (hz.eq_of_tgt _ _) (Category.id_comp _).symm
    δᵣ := fun X a => (0, 𝟙 (X ⊙ᵣ a))
    δᵣ_naturality_right := fun _ _ _ _ => Prod.ext (hz.eq_of_src _ _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    δᵣ_naturality_left := fun _ _ => Prod.ext (hz.eq_of_src _ _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    δᵣ_associativity := fun X a b => Prod.ext (hz.eq_of_src _ _) (by
      change 𝟙 _ ≫ (αᵣ X a b).hom = (αᵣ X a b).hom ≫ 𝟙 _ ≫ (𝟙 (X ⊙ᵣ a)) ⊵ᵣ b
      simp)
    δᵣ_unitality_inv := fun X => Prod.ext ((isZero_zero M.carrier).eq_of_src _ _)
      (Category.comp_id _).symm
    μᵣ_comp_δᵣ := fun _ _ => Prod.ext ((isZero_actionObj hz _).eq_of_src _ _)
      (Category.comp_id _)
    δᵣ_comp_μᵣ := fun _ _ => Prod.ext (hz.eq_of_src _ _) (Category.comp_id _) }

/-- A module functor between finite semisimple module categories is right exact as soon as it is
additive. -/
theorem preservesFiniteColimits_of_additive (F : M.carrier ⥤ N.carrier) [F.Additive] :
    PreservesFiniteColimits F :=
  TensorCat.preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k F

/-- The inclusion of the first factor. -/
noncomputable def inl : M ⟶ prodObj M N :=
  haveI := hasZeroObject_carrier N
  { functor := inlFunctor M N
    isRightExactLinear :=
      haveI hadd : (inlFunctor M N).Additive :=
        ⟨Prod.ext rfl ((isZero_zero N.carrier).eq_of_src _ _)⟩
      ⟨hadd, ⟨fun _ _ => Prod.ext rfl ((isZero_zero N.carrier).eq_of_src _ _)⟩,
        preservesFiniteColimits_of_additive M (prodObj M N) _⟩ }

/-- The inclusion of the second factor. -/
noncomputable def inr : N ⟶ prodObj M N :=
  haveI := hasZeroObject_carrier M
  { functor := inrFunctor M N
    isRightExactLinear :=
      haveI hadd : (inrFunctor M N).Additive :=
        ⟨Prod.ext ((isZero_zero M.carrier).eq_of_src _ _) rfl⟩
      ⟨hadd, ⟨fun _ _ => Prod.ext ((isZero_zero M.carrier).eq_of_src _ _) rfl⟩,
        preservesFiniteColimits_of_additive N (prodObj M N) _⟩ }

/-- The projection to the first factor commutes with the actions. -/
instance fstRightLinear : (CategoryTheory.Prod.fst M.carrier N.carrier).RightLinear A where
  μᵣ X a := 𝟙 (X.1 ⊙ᵣ a)
  μᵣ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μᵣ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μᵣ_associativity X a b := by
    change 𝟙 _ ≫ (αᵣ X.1 a b).hom = (αᵣ X.1 a b).hom ≫ (𝟙 (X.1 ⊙ᵣ a)) ⊵ᵣ b ≫ 𝟙 _
    simp
  μᵣ_unitality _ := (Category.id_comp _).symm
  δᵣ X a := 𝟙 (X.1 ⊙ᵣ a)
  δᵣ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δᵣ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δᵣ_associativity X a b := by
    change 𝟙 _ ≫ (αᵣ X.1 a b).hom = (αᵣ X.1 a b).hom ≫ 𝟙 _ ≫ (𝟙 (X.1 ⊙ᵣ a)) ⊵ᵣ b
    simp
  δᵣ_unitality_inv _ := (Category.comp_id _).symm
  μᵣ_comp_δᵣ _ _ := Category.comp_id _
  δᵣ_comp_μᵣ _ _ := Category.comp_id _

/-- The projection to the second factor commutes with the actions. -/
instance sndRightLinear : (CategoryTheory.Prod.snd M.carrier N.carrier).RightLinear A where
  μᵣ X a := 𝟙 (X.2 ⊙ᵣ a)
  μᵣ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μᵣ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μᵣ_associativity X a b := by
    change 𝟙 _ ≫ (αᵣ X.2 a b).hom = (αᵣ X.2 a b).hom ≫ (𝟙 (X.2 ⊙ᵣ a)) ⊵ᵣ b ≫ 𝟙 _
    simp
  μᵣ_unitality _ := (Category.id_comp _).symm
  δᵣ X a := 𝟙 (X.2 ⊙ᵣ a)
  δᵣ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δᵣ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δᵣ_associativity X a b := by
    change 𝟙 _ ≫ (αᵣ X.2 a b).hom = (αᵣ X.2 a b).hom ≫ 𝟙 _ ≫ (𝟙 (X.2 ⊙ᵣ a)) ⊵ᵣ b
    simp
  δᵣ_unitality_inv _ := (Category.comp_id _).symm
  μᵣ_comp_δᵣ _ _ := Category.comp_id _
  δᵣ_comp_μᵣ _ _ := Category.comp_id _

/-- The projection to the first factor. -/
def fst : prodObj M N ⟶ M where
  functor := CategoryTheory.Prod.fst M.carrier N.carrier
  isRightExactLinear :=
    haveI hadd : (CategoryTheory.Prod.fst M.carrier N.carrier).Additive := ⟨rfl⟩
    ⟨hadd, ⟨fun _ _ => rfl⟩, preservesFiniteColimits_of_additive (prodObj M N) M _⟩

/-- The projection to the second factor. -/
def snd : prodObj M N ⟶ N where
  functor := CategoryTheory.Prod.snd M.carrier N.carrier
  isRightExactLinear :=
    haveI hadd : (CategoryTheory.Prod.snd M.carrier N.carrier).Additive := ⟨rfl⟩
    ⟨hadd, ⟨fun _ _ => rfl⟩, preservesFiniteColimits_of_additive (prodObj M N) N _⟩

/-- A module functor all whose values are zero objects is a zero 1-morphism. -/
theorem isZero_of_forall_isZero {M N : SemisimpleModuleCat.{v, u} k A} (F : M ⟶ N)
    (h : ∀ X, IsZero (F.functor.obj X)) : IsZero F :=
  (IsZero.iff_id_eq_zero F).2 (hom₂_ext fun X => (h X).eq_of_src _ _)

/-- The identity functor of the product between the two composites of a projection and an
inclusion. -/
noncomputable def idBicone : BinaryBicone (fst M N ≫ inl M N) (snd M N ≫ inr M N) :=
  haveI := hasZeroObject_carrier M
  haveI := hasZeroObject_carrier N
  { pt := 𝟙 (prodObj M N)
    fst := ⟨
      { app := fun X => ((𝟙 X.1, 0) : X ⟶ (X.1, (0 : N.carrier)))
        naturality := fun _ _ _ => Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          (comp_zero.trans zero_comp.symm) }, fun _ _ => Prod.ext
        (by
          change 𝟙 _ ⊵ᵣ _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
          simp)
        ((isZero_zero N.carrier).eq_of_tgt _ _)⟩
    snd := ⟨
      { app := fun X => ((0, 𝟙 X.2) : X ⟶ ((0 : M.carrier), X.2))
        naturality := fun _ _ _ => Prod.ext (comp_zero.trans zero_comp.symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) }, fun _ _ => Prod.ext
        ((isZero_zero M.carrier).eq_of_tgt _ _)
        (by
          change 𝟙 _ ⊵ᵣ _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
          simp)⟩
    inl := ⟨
      { app := fun X => ((𝟙 X.1, 0) : (X.1, (0 : N.carrier)) ⟶ X)
        naturality := fun _ _ _ => Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          (zero_comp.trans zero_comp.symm) }, fun _ _ => Prod.ext
        (by
          change 𝟙 _ ⊵ᵣ _ ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
          simp)
        ((isZero_actionObj (isZero_zero N.carrier) _).eq_of_src _ _)⟩
    inr := ⟨
      { app := fun X => ((0, 𝟙 X.2) : ((0 : M.carrier), X.2) ⟶ X)
        naturality := fun _ _ _ => Prod.ext (zero_comp.trans zero_comp.symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) }, fun _ _ => Prod.ext
        ((isZero_actionObj (isZero_zero M.carrier) _).eq_of_src _ _)
        (by
          change 𝟙 _ ⊵ᵣ _ ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
          simp)⟩
    inl_fst := hom₂_ext fun _ => Prod.ext (Category.comp_id _) ((isZero_zero _).eq_of_src _ _)
    inl_snd := hom₂_ext fun _ => Prod.ext comp_zero zero_comp
    inr_fst := hom₂_ext fun _ => Prod.ext zero_comp comp_zero
    inr_snd := hom₂_ext fun _ => Prod.ext ((isZero_zero _).eq_of_src _ _) (Category.comp_id _) }

/-- The product is a direct sum in the bicategory of finite semisimple module categories. -/
noncomputable def binaryDirectSum : BinaryDirectSum M N :=
  haveI := hasZeroObject_carrier M
  haveI := hasZeroObject_carrier N
  { pt := prodObj M N
    ι₁ := inl M N
    ι₂ := inr M N
    π₁ := fst M N
    π₂ := snd M N
    ιπ₁ := RightModuleFunctor.isoMk (Iso.refl _) fun m a => by
      change 𝟙 _ ⊵ᵣ a ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
      simp
    ιπ₂ := RightModuleFunctor.isoMk (Iso.refl _) fun m a => by
      change 𝟙 _ ⊵ᵣ a ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
      simp
    isZero_ι₁_π₂ := isZero_of_forall_isZero _ fun _ => isZero_zero _
    isZero_ι₂_π₁ := isZero_of_forall_isZero _ fun _ => isZero_zero _
    bicone := idBicone M N
    isBilimit := isBinaryBilimitOfTotal _ (hom₂_ext fun X => by
      refine Prod.ext ?_ ?_
      · change 𝟙 X.1 ≫ 𝟙 X.1 + (0 : X.1 ⟶ (0 : M.carrier)) ≫ (0 : (0 : M.carrier) ⟶ X.1) = 𝟙 X.1
        rw [Category.comp_id, comp_zero, add_zero]
      · change (0 : X.2 ⟶ (0 : N.carrier)) ≫ (0 : (0 : N.carrier) ⟶ X.2) + 𝟙 X.2 ≫ 𝟙 X.2 = 𝟙 X.2
        rw [Category.comp_id, comp_zero, zero_add])
    biconeIso := Iso.refl _ }

variable (k A) in
/-- The zero category as a module category. -/
noncomputable abbrev zeroObj : SemisimpleModuleCat.{v, u} k A where
  carrier := TensorCat.ZeroCat.{v, u}
  action := TensorCat.trivialRightAction A TensorCat.ZeroCat.{v, u}
  isSemisimple := ⟨fun X => ⟨0, fun i => i.elim0, Bicone.mk X (fun i => i.elim0) (fun i => i.elim0)
    fun i => i.elim0, fun i => i.elim0, ⟨isBilimitOfTotal _ (Subsingleton.elim _ _)⟩, ⟨Iso.refl X⟩⟩⟩
  isLinearRightAction :=
    letI := TensorCat.trivialRightAction A TensorCat.ZeroCat.{v, u}
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ _ => Subsingleton.elim _ _⟩

variable (k A) in
/-- The bicategory of finite semisimple module categories has a zero object and direct sums,
its categories of 1-morphisms having finite biproducts. -/
theorem hasFiniteDirectSums
    (hbi : ∀ M N : SemisimpleModuleCat.{v, u} k A, HasFiniteBiproducts (M ⟶ N)) :
    HasFiniteDirectSums (SemisimpleModuleCat.{v, u} k A) where
  homBiproducts := hbi
  whiskerLeft_add := (locallyLinear (k := k) (A := A)).whiskerLeft_add
  add_whiskerRight := (locallyLinear (k := k) (A := A)).add_whiskerRight
  exists_isZero := ⟨zeroObj k A, isZero_of_forall_isZero _ fun X => TensorCat.ZeroCat.isZero X⟩
  nonempty_binaryDirectSum M N := ⟨binaryDirectSum M N⟩

end CategoryTheory.SemisimpleModuleCat
