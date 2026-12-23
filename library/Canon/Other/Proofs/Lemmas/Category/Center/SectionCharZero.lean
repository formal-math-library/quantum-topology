import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Lemmas.Category.Center.Section
import Canon.Other.Proofs.Lemmas.Category.Rigidity.Multifusion
import Canon.Other.Proofs.Lemmas.Category.ScalarExtension.Center
import Canon.Other.Proofs.Lemmas.Category.ScalarExtension.Splitting
import Canon.Other.Proofs.Lemmas.Category.Splitting.Inverse
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Split epimorphisms of the centre of a multifusion category in characteristic zero

A morphism of the centre of a multifusion category over a field of characteristic zero that has
a section in the category has one in the centre. Over the algebraic closure this is the averaging
argument, and a linear functional brings the section back to the field.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.6.
-/

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory Limits

namespace Canon.DrinfeldCenter

universe w u

attribute [local instance] karoubiLinear karoubiMonoidal karoubiMonoidalPreadditive
  karoubiMonoidalLinear karoubiRigidCategory

/-- In characteristic zero a morphism of the centre of a multifusion category with a section in
the category has a section in the centre. -/
theorem exists_section {k : Type w} [Field k] [CharZero k] {C : Type u} [Category.{w} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [IsMultifusionCategory k C] {X Y : DrinfeldCenter C} (p : X ⟶ Y)
    (r : Y.1 ⟶ X.1) (hr : r ≫ p.f = 𝟙 Y.1) : ∃ t : Y ⟶ X, t ≫ p = 𝟙 Y := by
  classical
  let K := AlgebraicClosure k
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := k)
  have := Abelian.hasFiniteBiproducts (C := C)
  let SE := ScalarExtension k K C
  have : HasFiniteBiproducts SE := ScalarExtension.hasFiniteBiproducts
  obtain ⟨ι, _, s, hs⟩ := ScalarExtension.exists_finite_splittingFamily (k := k) K (C := C)
  let : Abelian (Karoubi SE) := hs.abelian
  have hf : Finite (SimpleClass (Karoubi SE)) := hs.finite_simpleClass
  have : IsMultifusionCategory K (Karoubi SE) :=
    { toIsSemisimpleCategory := hs.isSemisimpleCategory
      finiteDimensional_hom := hs.finite_hom_all
      finite_simpleClass := hf }
  have : IsSemisimpleCategory (Karoubi SE) := hs.isSemisimpleCategory
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let := Fintype.ofFinite (SimpleClass (Karoubi SE))
  let ψ : ∀ c : SimpleClass (Karoubi SE), c.rep ≅ ((c.rep)ᘁ)ᘁ := fun c =>
    (nonempty_doubleDual_iso K c.rep).some
  obtain ⟨τ, hτ⟩ := exists_isIso_weightedLoop K ψ
  let p' := karoubiMap (ScalarExtension.centerMap k K p)
  let r' : (karoubiObj (ScalarExtension.centerObj k K Y)).1 ⟶
      (karoubiObj (ScalarExtension.centerObj k K X)).1 :=
    ⟨ScalarExtension.homMk 1 r, (Category.id_comp _).trans (Category.comp_id _)⟩
  obtain ⟨t, ht⟩ := exists_section_of_weightedLoop
    (isSplittingFamily_rep_equiv K (Equiv.refl (SimpleClass (Karoubi SE)))) τ (fun _ => rfl) hτ
    p' r' (Karoubi.hom_ext _ _ <| by
      change ScalarExtension.homMk (1 : K) r ≫ ScalarExtension.homMk 1 p.f =
        ScalarExtension.homMk 1 (𝟙 Y.1)
      rw [ScalarExtension.homMk_comp, one_mul, hr])
  obtain ⟨l, hl⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k K).injective)
  have hl1 : l 1 = 1 := by simpa using LinearMap.congr_fun hl 1
  let t₁ : ScalarExtension.centerObj k K Y ⟶ ScalarExtension.centerObj k K X :=
    { f := t.f.f
      comm := fun U => by
        let g : (⟨Y.1⟩ : SE) ⟶ ⟨X.1⟩ := t.f.f
        let V : SE := U
        have h : (g ⊗ₘ 𝟙 V) ≫ (⟨X.1⟩ : SE) ◁ 𝟙 V ≫ (ScalarExtension.mapIso (X.2.β V.obj)).hom =
            ((⟨Y.1⟩ : SE) ◁ 𝟙 V ≫ (ScalarExtension.mapIso (Y.2.β V.obj)).hom) ≫ (𝟙 V ⊗ₘ g) :=
          congrArg Karoubi.Hom.f (t.comm ⟨V, 𝟙 V, Category.comp_id _⟩)
        simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, tensorHom_id] at h
        exact h }
  refine ⟨{ f := ScalarExtension.descend l t₁.f
            comm := fun U => ScalarExtension.descend_comm l t₁ U }, hom_ext ?_⟩
  have h : (t₁.f : (⟨Y.1⟩ : SE) ⟶ ⟨X.1⟩) ≫ ScalarExtension.homMk 1 p.f =
      ScalarExtension.homMk 1 (𝟙 Y.1) :=
    congrArg (fun q : karoubiObj _ ⟶ karoubiObj _ => q.f.f) ht
  refine ((ScalarExtension.descend_comp l _ _).symm.trans (congrArg _ h)).trans ?_
  refine (ScalarExtension.descend_homMk l (1 : K) (𝟙 Y.1)).trans ?_
  rw [hl1, one_smul]
  rfl

end Canon.DrinfeldCenter
