/-
The module category of right modules over a connected condensable algebra.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.CategoryTheory.Monoidal.TransitiveIndecomposable
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.Condensation.GaussSum
import Canon.Lemmas.TensorCat.RightModBridge.Equivalence
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.RightModule.LeftAction

/-!
# Right modules over a connected algebra as a module category

* `TensorCat.RightMod.regular`: an algebra as a right module over itself.
* `TensorCat.RightMod.finrank_actionObj_regular_hom`: morphisms out of `c ⊙ A` are the morphisms
  out of `c`.
* `TensorCat.RightMod.isFiniteAbelian_and_isSemisimple`: over a condensable algebra of a braided
  fusion category the right modules form a semisimple finite abelian category.
* `TensorCat.RightMod.simple_regular`: if they are semisimple and the algebra is connected, the
  regular module is simple.
* `TensorCat.RightMod.isIndecomposableModuleCategory`: then they form an indecomposable module
  category.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

namespace TensorCat.RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The regular module: an algebra acting on itself by multiplication. -/
abbrev regular (A : C) [MonObj A] : RightMod A where
  X := A
  act := μ
  act_one := MonObj.mul_one A
  act_mul := MonObj.mul_assoc_flip A

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (A : C) [MonObj A]

/-- Morphisms of modules out of `c ⊙ A` are the morphisms out of `c`. -/
theorem finrank_actionObj_regular_hom (c : C) (M : RightMod A) :
    Module.finrank k (c ⊙ₗ regular A ⟶ M) = Module.finrank k (c ⟶ M.X) :=
  (freeHomLinearEquiv k c M).finrank_eq

/-- The endomorphisms of the regular module are the morphisms `𝟙 ⟶ A`. -/
theorem finrank_regular_end :
    Module.finrank k (regular A ⟶ regular A) = Module.finrank k (𝟙_ C ⟶ A) := by
  rw [← finrank_actionObj_regular_hom k A (𝟙_ C) (regular A)]
  exact (Linear.homCongr k (λₗ (regular A)).symm (Iso.refl _)).finrank_eq

variable {A}

/-- Over a condensable algebra of a braided fusion category the right modules form a semisimple
finite abelian category. -/
theorem isFiniteAbelian_and_isSemisimple [BraidedCategory C] [IsFusion k C]
    (hA : IsCondensable k A) : IsFiniteAbelian k (RightMod A) ∧ IsSemisimple (RightMod A) := by
  have := hA.1
  have := IsMultitensor.hasCoequalizers k C
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft k
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight k
  have := isFusion_of_isCondensable k A hA
  exact ⟨inferInstance, inferInstance⟩

variable {k}

/-- If right modules are semisimple and the algebra is connected, the regular module is simple. -/
theorem simple_regular [IsSemisimple (RightMod A)] (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) :
    Simple (regular A) := by
  rw [← finrank_regular_end k A] at hA
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject (regular A)
  have h0 : 𝟙 (regular A) ≠ 0 := fun h => by
    have : Subsingleton (regular A ⟶ regular A) :=
      ⟨fun f g => by rw [← Category.id_comp f, ← Category.id_comp g, h, zero_comp, zero_comp]⟩
    rw [Module.finrank_zero_of_subsingleton] at hA
    exact zero_ne_one hA
  obtain ⟨j, hj⟩ : ∃ j, e.hom ≫ b.π j ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine h0 ?_
    rw [← e.hom_inv_id, ← Category.id_comp e.inv, ← IsBilimit.total hb, Preadditive.sum_comp,
      Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, reassoc_of% hall i, zero_comp]
  have hip : (b.ι j ≫ e.inv) ≫ e.hom ≫ b.π j = 𝟙 (S j) := by simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 hA ((e.hom ≫ b.π j) ≫ b.ι j ≫ e.inv)
  have hc1 : c = 1 := by
    refine smul_left_injective k hj ?_
    change c • (e.hom ≫ b.π j) = (1 : k) • (e.hom ≫ b.π j)
    conv_lhs => rw [← Category.id_comp (e.hom ≫ b.π j), ← Linear.smul_comp, hc, Category.assoc,
      hip, Category.comp_id]
    rw [one_smul]
  have := hS j
  exact Simple.of_iso (⟨e.hom ≫ b.π j, b.ι j ≫ e.inv, by rw [← hc, hc1, one_smul], hip⟩ :
    regular A ≅ S j)

open ZeroObject in
/-- Right modules over a connected algebra form an indecomposable module category when they are
semisimple. -/
theorem isIndecomposableModuleCategory [RightRigidCategory C] [HasZeroObject C]
    [IsLocallyFinite k (RightMod A)] [IsSemisimple (RightMod A)]
    (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) :
    IsIndecomposableModuleCategory C (RightMod A) := by
  have := actionLinear k A
  have hR : Simple (regular A) := simple_regular hA
  have : Nonempty { M : RightMod A // Simple M } := ⟨⟨_, hR⟩⟩
  have hz : IsZero (free A (0 : C)) := (IsZero.iff_id_eq_zero _).2 (hom_ext (by
    change 𝟙 ((0 : C) ⊗ A) = 0
    rw [← id_whiskerRight, (isZero_zero C).eq_of_src (𝟙 (0 : C)) 0,
      MonoidalPreadditive.zero_whiskerRight]))
  refine isIndecomposableModuleCategory_of_connected
    (fun M : { M : RightMod A // Simple M } => M.1) (free A 0) hz
    (fun M => haveI := M.2; id_nonzero M.1) (fun M p hp => ?_) (fun m hm => ?_)
    (fun c => ?_) fun i j => ?_
  · refine or_iff_not_imp_left.2 fun h => ?_
    have := SemisimpleAbelian.isIso_of_simple_of_isLocallyFinite k M.2 M.2 p h
    rw [← cancel_epi p, hp, Category.comp_id]
  · obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject m
    rw [IsZero.iff_id_eq_zero, ← e.hom_inv_id, ← Category.id_comp e.inv, ← IsBilimit.total hb,
      Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Category.assoc, hm ⟨S i, hS i⟩ (b.ι i ≫ e.inv), comp_zero, comp_zero]
  · refine (IsZero.iff_id_eq_zero _).2 (hom_ext ?_)
    change 𝟙 (c ⊗ ((0 : C) ⊗ A)) = 0
    have h0 : 𝟙 ((0 : C) ⊗ A) = 0 := congrArg Subtype.val ((IsZero.iff_id_eq_zero _).1 hz)
    rw [← MonoidalCategory.whiskerLeft_id, h0, MonoidalPreadditive.whiskerLeft_zero]
  · have hne : ∀ M : RightMod A, Simple M → ∃ f : M.X ⊙ₗ regular A ⟶ M, f ≠ 0 := fun M hM => by
      refine ⟨freeDesc M (𝟙 M.X), fun h => id_nonzero M (hom_ext ?_)⟩
      have h₀ : 𝟙 M.X ▷ A ≫ M.act = (0 : M.X ⊗ A ⟶ M.X) := congrArg Subtype.val h
      exact ((congrArg (FreeMod.unit A M.X ≫ ·) h₀).trans comp_zero).symm.trans
        (unit_whiskerRight_act M (𝟙 M.X)) |>.symm
    refine .trans (.single ?_) (.single (b := j) (a := ⟨regular A, hR⟩) ?_)
    · obtain ⟨f, hf⟩ := hne i.1 i.2
      obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f
      let adj := actionLeftAdjunction (RightMod A) i.1.X (i.1.Xᘁ : C)
      refine ⟨_, (adj.homEquiv i.1 (regular A)).symm g, fun h => hf ?_⟩
      have hz' : (adj.homEquiv i.1 (regular A)) 0 = 0 := by
        rw [Adjunction.homEquiv_unit]
        change _ ≫ (actionLeft (RightMod A) i.1.X).map 0 = 0
        rw [show (actionLeft (RightMod A) i.1.X).map (0 : _ ⟶ regular A) = 0 from
          hom_ext (MonoidalPreadditive.whiskerLeft_zero ..), comp_zero]
      have hg0 : g = 0 := ((Equiv.symm_apply_eq _).1 h).trans hz'
      rw [← hg, hg0, zero_comp, comp_zero]
    · exact ⟨j.1.X, hne j.1 j.2⟩

variable (k)

end TensorCat.RightMod
