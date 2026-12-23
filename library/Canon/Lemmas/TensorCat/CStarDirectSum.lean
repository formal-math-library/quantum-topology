/-
The direct sum of two C*-module categories.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.CStarModule

/-!
# The direct sum of two C*-module categories

The direct sum of two module categories (`CategoryTheory.MonoidalCategory.prodLeftAction`) is linear
and has a dagger componentwise.

* `TensorCat.DirectSum.linear`, `TensorCat.DirectSum.daggerCategory`: these structures.
* `TensorCat.DirectSum.isCStarModuleCategory`: the direct sum of two C*-module categories is a
  C*-module category.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ w

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat.DirectSum

section Linear

variable (M : Type u₂) [Category.{v₂} M] [Preadditive M] (N : Type u₃) [Category.{v₃} N]
  [Preadditive N]

/-- The direct sum is preadditive componentwise. -/
@[reducible]
def preadditive : Preadditive (M × N) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ f f' g := Prod.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
    (Preadditive.add_comp _ _ _ f.2 f'.2 g.2)
  comp_add _ _ _ f g g' := Prod.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)
    (Preadditive.comp_add _ _ _ f.2 g.2 g'.2)

attribute [local instance] preadditive

variable (k : Type w) [Field k] [Linear k M] [Linear k N]

/-- The direct sum is linear componentwise. -/
@[reducible]
def linear : Linear k (M × N) where
  homModule X Y := inferInstanceAs (Module k ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  smul_comp _ _ _ r f g := Prod.ext (Linear.smul_comp _ _ _ r f.1 g.1)
    (Linear.smul_comp _ _ _ r f.2 g.2)
  comp_smul _ _ _ f r g := Prod.ext (Linear.comp_smul _ _ _ f.1 r g.1)
    (Linear.comp_smul _ _ _ f.2 r g.2)

attribute [local instance] linear

variable {k} in
/-- Every nonzero object of a finite semisimple category receives a nonzero morphism from one of
finitely many objects. -/
theorem exists_generators (k : Type w) [Field k] [Linear k M] [IsFiniteAbelian k M]
    [IsSemisimple M] : ∃ (n : ℕ) (S : Fin n → M), ∀ X : M, 𝟙 X ≠ 0 → ∃ (i : Fin n) (f : S i ⟶ X), f ≠ 0 := by
  obtain ⟨n, S, -, hall⟩ := IsFiniteAbelian.finite_simples (k := k) (C := M)
  refine ⟨n, S, fun X hX => ?_⟩
  obtain ⟨l, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject X
  obtain ⟨j, hj⟩ : ∃ j, b.ι j ≠ 0 := by
    by_contra! h
    have h0 : 𝟙 b.pt = 0 := (IsBilimit.total hb).symm.trans
      (Finset.sum_eq_zero fun j _ => by rw [h j, comp_zero])
    exact hX (by rw [← e.hom_inv_id, ← Category.id_comp e.inv, h0, zero_comp, comp_zero])
  obtain ⟨i, ⟨f⟩⟩ := hall (T j) (hT j)
  exact ⟨i, f.inv ≫ b.ι j ≫ e.inv, by simpa [Preadditive.IsIso.comp_left_eq_zero] using hj⟩

open ZeroObject in
/-- The direct sum of two finite semisimple categories is finite and semisimple. -/
theorem isFiniteAbelian_and_isSemisimple [IsFiniteAbelian k M] [IsSemisimple M]
    [IsFiniteAbelian k N] [IsSemisimple N] :
    IsFiniteAbelian k (M × N) ∧ IsSemisimple (M × N) := by
  have := IsLocallyFinite.hasFiniteBiproducts k M
  have := IsLocallyFinite.hasFiniteBiproducts k N
  have : HasZeroObject M := let := IsLocallyFinite.toAbelian k M; inferInstance
  have : HasZeroObject N := let := IsLocallyFinite.toAbelian k N; inferInstance
  have := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k (C := M)
  have := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k (C := N)
  have : HasFiniteBiproducts (M × N) := ⟨fun n => ⟨fun F => HasBiproduct.mk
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
  have : IsIdempotentComplete (M × N) := ⟨fun X e he => by
    obtain ⟨Z, i, p, h, h'⟩ := IsIdempotentComplete.idempotents_split X.1 e.1
      (congrArg (fun t : X ⟶ X => t.1) he)
    obtain ⟨W, j, q, g, g'⟩ := IsIdempotentComplete.idempotents_split X.2 e.2
      (congrArg (fun t : X ⟶ X => t.2) he)
    exact ⟨(Z, W), (i, j), (p, q), Prod.ext h g, Prod.ext h' g'⟩⟩
  have hreg : ∀ {X Y : M × N} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
    intro X Y f
    obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f.1
    obtain ⟨g', hg'⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f.2
    exact ⟨(g, g'), Prod.ext hg hg'⟩
  have hfin : ∀ X Y : M × N, Module.Finite k (X ⟶ Y) := fun X Y =>
    have : Module.Finite k (X.1 ⟶ Y.1) := IsLocallyFinite.finite_hom _ _
    have : Module.Finite k (X.2 ⟶ Y.2) := IsLocallyFinite.finite_hom _ _
    inferInstanceAs (Module.Finite k ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  obtain ⟨n, S, hS⟩ := exists_generators M k
  obtain ⟨m, T, hT⟩ := exists_generators N k
  refine ⟨SemisimpleAbelian.isFiniteAbelian_of_regular k hreg hfin
    (Sum.elim (fun i => (S i, (0 : N))) fun j => ((0 : M), T j)) fun X hX => ?_,
    SemisimpleAbelian.isSemisimple_of_regular k hreg fun X => hfin X X⟩
  by_cases h : 𝟙 X.1 = 0
  · obtain ⟨j, f, hf⟩ := hT X.2 fun h' => hX (Prod.ext h h')
    exact ⟨.inr j, (0, f), fun h0 => hf (congrArg (fun t : _ ⟶ X => t.2) h0)⟩
  · obtain ⟨i, f, hf⟩ := hS X.1 h
    exact ⟨.inl i, (f, 0), fun h0 => hf (congrArg (fun t : _ ⟶ X => t.1) h0)⟩

end Linear

section Dagger

open DaggerCategory

variable (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [DaggerCategory M]
  (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear ℂ N] [DaggerCategory N]

attribute [local instance] preadditive linear

/-- The componentwise dagger on the direct sum. -/
@[reducible]
def daggerCategory : DaggerCategory (M × N) where
  dagger :=
    { toFun := fun f => (dagger f.1, dagger f.2)
      map_add' := fun f g => Prod.ext (map_add dagger f.1 g.1) (map_add dagger f.2 g.2)
      map_smul' := fun r f => Prod.ext (map_smulₛₗ dagger r f.1) (map_smulₛₗ dagger r f.2) }
  dagger_comp f g := Prod.ext (dagger_comp f.1 g.1) (dagger_comp f.2 g.2)
  dagger_dagger f := Prod.ext (dagger_dagger f.1) (dagger_dagger f.2)

attribute [local instance] daggerCategory

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [hC : IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] [MonoidalLeftAction C M]
  [hM : IsCStarModuleCategory C M] [MonoidalLeftAction C N] [hN : IsCStarModuleCategory C N]

/-- The direct sum of two C*-module categories is a C*-module category. -/
theorem isCStarModuleCategory : IsCStarModuleCategory C (M × N) := by
  have := hC.toIsMultifusion.toIsMultitensor.toIsLocallyFinite
  have := hC.toIsMultifusion.toIsSemisimple
  obtain ⟨_, _⟩ := hM.finite_semisimple
  obtain ⟨_, _⟩ := hN.finite_semisimple
  have hfs := isFiniteAbelian_and_isSemisimple M N ℂ
  have := hfs.1.toIsLocallyFinite
  have := hfs.2
  have : ActionLinear ℂ C (M × N) :=
    { add_actionHomLeft := fun f g X => Prod.ext
        (ActionLinear.add_actionHomLeft (k := ℂ) f g X.1)
        (ActionLinear.add_actionHomLeft (k := ℂ) f g X.2)
      actionHomRight_add := fun c _ _ f g => Prod.ext
        (ActionLinear.actionHomRight_add (k := ℂ) c f.1 g.1)
        (ActionLinear.actionHomRight_add (k := ℂ) c f.2 g.2)
      smul_actionHomLeft := fun r _ _ f X => Prod.ext
        (ActionLinear.smul_actionHomLeft r f X.1) (ActionLinear.smul_actionHomLeft r f X.2)
      actionHomRight_smul := fun r c _ _ f => Prod.ext
        (ActionLinear.actionHomRight_smul r c f.1) (ActionLinear.actionHomRight_smul r c f.2) }
  exact
    { isExactModuleCategory_of_isSemisimple ℂ C (M × N) with
      finite_semisimple := hfs
      eq_zero_of_dagger_comp_self := fun {_ Y} f h => Prod.ext
        (hM.eq_zero_of_dagger_comp_self f.1 (congrArg (fun t : Y ⟶ Y => t.1) h))
        (hN.eq_zero_of_dagger_comp_self f.2 (congrArg (fun t : Y ⟶ Y => t.2) h))
      cstarPositive := fun _ _ f => by
        obtain ⟨g, hg⟩ := hM.cstarPositive f.1
        obtain ⟨g', hg'⟩ := hN.cstarPositive f.2
        exact ⟨(g, g'), Prod.ext hg hg'⟩
      dagger_actionHom := fun f g => Prod.ext (hM.dagger_actionHom f g.1)
        (hN.dagger_actionHom f g.2)
      dagger_actionAssocIso := fun c c' X => Prod.ext (hM.dagger_actionAssocIso c c' X.1)
        (hN.dagger_actionAssocIso c c' X.2)
      dagger_actionUnitIso := fun X => Prod.ext (hM.dagger_actionUnitIso X.1)
        (hN.dagger_actionUnitIso X.2) }

end Dagger

end TensorCat.DirectSum
