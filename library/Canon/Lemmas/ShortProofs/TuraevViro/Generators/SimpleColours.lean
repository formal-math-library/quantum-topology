/-
The duals of the simple objects as a simple family of colours.
-/
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.SimpleFamily
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.ColourDescent

/-!
# Simple colours

Taking duals turns a split semisimple family into a simple family, and so does a linear
equivalence.  So the images of the duals of the simple objects of a fusion category are colours
over which pieces may be glued.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.IsSimpleFamily.map`, `IsSimpleFamily.comp_equiv`: images
  under equivalences and renumberings.
* `ShortProofs.TuraevViroExtended.Pieces.isSimpleFamily_rightDual`: duals of a split semisimple
  family.
* `ShortProofs.TuraevViroExtended.Pieces.isSimpleFamily_map_rightDual_out`: the colours of the
  classes of simple objects.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v v' u u' t

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {k : Type w} [Field k]

/-- An equivalence of linear categories carries a simple family to one. -/
theorem IsSimpleFamily.map {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
    {E' : Type u'} [Category.{v'} E'] [Preadditive E'] [Linear k E'] {J : Type t} {G : J → E}
    (hG : IsSimpleFamily k G) (F : E ⥤ E') [F.IsEquivalence] [F.Additive] [F.Linear k] :
    IsSimpleFamily k fun j => F.obj (G j) where
  generates := generatesSummands_map F hG.generates
  eq_zero h f := by
    obtain ⟨g, rfl⟩ := F.map_surjective f
    rw [hG.eq_zero h g, F.map_zero]
  bijective_smul j := by
    constructor
    · exact fun r s h => (hG.bijective_smul j).1 (F.map_injective (by simpa using h))
    · intro f
      obtain ⟨g, rfl⟩ := F.map_surjective f
      obtain ⟨r, rfl⟩ := (hG.bijective_smul j).2 g
      exact ⟨r, by simp⟩

/-- A renumbering of a simple family is one. -/
theorem IsSimpleFamily.comp_equiv {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
    {J : Type t} {G : J → E} (hG : IsSimpleFamily k G) {J' : Type u'} (σ : J' ≃ J) :
    IsSimpleFamily k fun j => G (σ j) where
  generates := generatesSummands_of_iso hG.generates fun j =>
    ⟨σ.symm j, ⟨eqToIso (congrArg G (σ.apply_symm_apply j).symm)⟩⟩
  eq_zero h f := hG.eq_zero (fun h' => h (σ.injective h')) f
  bijective_smul j := hG.bijective_smul (σ j)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- The duals of a split semisimple family without zero members form a simple family. -/
theorem isSimpleFamily_rightDual {ι : Type t} {X : ι → C}
    (h : CenterInduction.IsSplitSemisimple k X) (h₀ : ∀ i, 𝟙 (X i) ≠ 0) :
    IsSimpleFamily k fun i => (HasRightDual.rightDual (X i) : C) where
  generates W := by
    obtain ⟨Y, ⟨a⟩⟩ : ∃ Y : C, Nonempty (W ≅ HasRightDual.rightDual Y) :=
      ⟨(ᘁW : C), ⟨rightDualIso inferInstance (RightRigidCategory.rightDual (ᘁW : C)).exact⟩⟩
    obtain ⟨d⟩ := h.decomp Y
    have hd : ∑ l, (d.ι l)ᘁ ≫ (d.π l)ᘁ = 𝟙 (HasRightDual.rightDual Y : C) := by
      rw [← rightAdjointMate_id (X := Y), ← d.total]
      exact (Finset.sum_congr rfl fun l _ => (comp_rightAdjointMate).symm).trans
        (map_sum (AddMonoidHom.mk' (fun g : Y ⟶ Y => gᘁ) rightAdjointMate_add) _ _).symm
    refine ⟨d.n, d.idx, fun l => a.hom ≫ (d.ι l)ᘁ, fun l => (d.π l)ᘁ ≫ a.inv, ?_⟩
    simp only [Category.assoc, ← Preadditive.comp_sum]
    rw [← a.hom_inv_id]
    refine congrArg (a.hom ≫ ·) ?_
    simp only [← Category.assoc, ← Preadditive.sum_comp, hd, Category.id_comp]
  eq_zero {i j} hij f := by
    obtain ⟨g, rfl⟩ := rightAdjointMate_surjective f
    have := h.orth (Ne.symm hij)
    rw [Subsingleton.elim g 0]
    exact map_zero (AddMonoidHom.mk' (fun g : X j ⟶ X i => gᘁ) rightAdjointMate_add)
  bijective_smul i := by
    constructor
    · intro r s hrs
      have hg : ((r • 𝟙 (X i))ᘁ : (HasRightDual.rightDual (X i) : C) ⟶ _) = (s • 𝟙 (X i))ᘁ := by
        simpa only [rightAdjointMate_smul, rightAdjointMate_id] using hrs
      exact smul_left_injective k (h₀ i) (rightAdjointMate_injective hg)
    · intro f
      obtain ⟨g, rfl⟩ := rightAdjointMate_surjective f
      obtain ⟨r, rfl⟩ := h.scalar i g
      exact ⟨r, by simp [rightAdjointMate_smul]⟩

variable {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]

/-- The images of the duals of the simple objects of a fusion category under a linear
equivalence form a simple family. -/
theorem isSimpleFamily_map_rightDual_out [IsAlgClosed k] (hC : TensorCat.IsFusion k C)
    (F : C ⥤ E) [F.IsEquivalence] [F.Additive] [F.Linear k] :
    IsSimpleFamily k fun z : TensorCat.SimpleClass C =>
      F.obj (HasRightDual.rightDual z.out : C) :=
  (isSimpleFamily_rightDual (TensorCat.isSplitSemisimple_out k hC)
    TensorCat.SimpleClass.id_out_ne_zero).map F

end ShortProofs.TuraevViroExtended.Pieces
