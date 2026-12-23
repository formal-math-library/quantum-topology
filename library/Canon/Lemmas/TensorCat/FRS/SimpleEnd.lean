/-
Simple bimodules over separable algebras are those with scalar endomorphisms.
-/
import Canon.Lemmas.Bimod.Idempotents
import Canon.Lemmas.Bimod.Regular
import Canon.Lemmas.TensorCat.FRS.Bridge
import Canon.TensorCat.FRS.SimpleBimodule
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Simple bimodules and their endomorphisms

* `CategoryTheory.BimoduleStructure.isSimple_iff_finrank_eq_one`: over separable algebras of a
  category in which every morphism is von Neumann regular and idempotents split, and over an
  algebraically closed field, a non-zero bimodule is simple exactly when its endomorphisms form a
  space of dimension one.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

namespace CategoryTheory.BimoduleStructure

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsIdempotentComplete C] {A B M : C} [MonObj A] [MonObj B]

/-- A non-zero bimodule over separable algebras is simple exactly when the space of its
endomorphisms has dimension one. -/
theorem isSimple_iff_finrank_eq_one (hA : TensorCat.IsSeparableAlgebra A)
    (hB : TensorCat.IsSeparableAlgebra B)
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (P : BimoduleStructure A B M) (hM : ¬ IsZero M) [Module.Finite k (P.homSubmodule k P)] :
    P.IsSimple ↔ Module.finrank k (P.homSubmodule k P) = 1 := by
  let X := P.toBimodObj
  rw [(homLinearEquiv k P P).finrank_eq]
  have : Module.Finite k (X ⟶ X) := Module.Finite.equiv (homLinearEquiv k P P)
  have hregB : ∀ {U V : Bimod (Mon.mk A) (Mon.mk B)} (f : U ⟶ V),
      ∃ g : V ⟶ U, f ≫ g ≫ f = f :=
    fun f => TensorCat.Bimod.exists_comp_comp_eq (A := Mon.mk A) (B := Mon.mk B) hA hB hreg f
  have hid : (𝟙 X : X ⟶ X) ≠ 0 := fun h =>
    hM ((IsZero.iff_id_eq_zero M).2 (congrArg Bimod.Hom.hom h))
  refine ⟨fun h => ?_, fun h => ⟨hM, fun N Q f hl hr hf hf0 => ?_⟩⟩
  · -- an idempotent is zero or the identity
    have hidem : ∀ e : X ⟶ X, e ≫ e = e → e ≠ 0 → e = 𝟙 X := by
      intro e he he0
      obtain ⟨Y, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split M e.hom
        (congrArg Bimod.Hom.hom he : e.hom ≫ e.hom = e.hom)
      have hl := (TensorCat.Bimod.ofSplitι e i p hip hpi).left_act_hom
      have hr := (TensorCat.Bimod.ofSplitι e i p hip hpi).right_act_hom
      let S := TensorCat.Bimod.ofSplit e i p hip hpi
      let Q : BimoduleStructure A B Y :=
        ⟨S.actLeft, S.actRight, S.one_actLeft, S.left_assoc, S.actRight_one, S.right_assoc,
          S.middle_assoc⟩
      have hmono : Mono i := (⟨⟨p, hip⟩⟩ : IsSplitMono i).1.elim fun s => SplitMono.mono s
      have hi0 : i ≠ 0 := fun h0 => he0 (Bimod.hom_ext _ _ (by rw [← hpi, h0, comp_zero]; rfl))
      have := h.2 Y Q i hl.symm hr.symm hmono hi0
      refine Bimod.hom_ext _ _ ?_
      have hp : p = inv i := (IsIso.inv_eq_of_hom_inv_id hip).symm
      rw [← hpi, hp, IsIso.inv_hom_id]
      rfl
    refine CategoryTheory.finrank_endomorphism_eq_one (𝕜 := k) (X := X) fun f => ⟨fun hf h0 => ?_,
      fun h0 => ?_⟩
    · refine hid ?_
      subst h0
      rw [← IsIso.hom_inv_id (0 : X ⟶ X), zero_comp]
    · obtain ⟨g, hg⟩ := hregB f
      have h1 : f ≫ g = 𝟙 X := hidem _ (by rw [← Category.assoc, Category.assoc f g f, hg])
        (fun h => h0 (by rw [← hg, ← Category.assoc, h, zero_comp]))
      have h2 : g ≫ f = 𝟙 X := hidem _ (by rw [Category.assoc, hg])
        (fun h => h0 (by rw [← hg, h, comp_zero]))
      exact ⟨g, h1, h2⟩
  · let Φ : Q.toBimodObj ⟶ X := { hom := f, left_act_hom := hl.symm, right_act_hom := hr.symm }
    obtain ⟨g, hg⟩ := hregB Φ
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 X) hid).1 h (g ≫ Φ)
    let g' : M ⟶ N := g.hom
    have hc' : g' ≫ f = c • 𝟙 M := (congrArg Bimod.Hom.hom hc).symm
    have hg' : f ≫ g' ≫ f = f := congrArg Bimod.Hom.hom hg
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [hc', zero_smul, comp_zero] at hg'
      exact hf0 hg'.symm
    have hs : (c⁻¹ • g') ≫ f = 𝟙 M := by
      rw [Linear.smul_comp, hc', smul_smul, inv_mul_cancel₀ hc0, one_smul]
    exact ⟨c⁻¹ • g', by rw [← cancel_mono f, Category.assoc, hs, Category.comp_id,
      Category.id_comp], hs⟩

end CategoryTheory.BimoduleStructure
