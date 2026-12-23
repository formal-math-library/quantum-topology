/-
Full inclusions of representations into a modular category that respect only one of the braiding
and the twist.
-/
import Canon.Lemmas.TensorCat.VecG.CharacterModular
import Canon.Lemmas.TensorCat.VecG.FluxInclusion
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.Lemmas.TensorCat.VecG.SuperModels

/-!
# The toric code with a sign in its twist

Multiplying the twist of the toric code by the character that is `-1` on the fermion and on one of
the bosons gives a modular category in which both have dimension `-1`.  The fermion, of twist `1`,
carries the representations of the group with two elements fully and faithfully, with trivial
twist, but not their symmetry; the boson, of twist `-1`, carries them with their symmetry, but not
with trivial twist.

## Main results

* `TensorCat.VecG.exists_fermionInclusion`, `TensorCat.VecG.exists_bosonInclusion`: these functors.
-/

open CategoryTheory MonoidalCategory groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

noncomputable section

namespace TensorCat.VecG

/-- The sign of the first coordinate. -/
def firstSign : Multiplicative (ZMod 2 × ZMod 2) →* ℂˣ :=
  MonoidHom.mk' (fun g => zsign ℂ g.toAdd.1) fun a b => by simp [zsign_add]

/-- The diagonal of the group with two elements, without the braiding scalars. -/
def diagonalHom : CocycleHom (1 : mulCocycles₃ GroupTwo ℂˣ) (toCocycle (toricCocycle ℂ)) :=
  { (sVecToToric ℂ).toCocycleHom with map_cocycle := fun _ _ _ => rfl }

/-- The first factor of the toric code, which braids trivially with itself. -/
def bosonHom : AbelianCocycleHom (1 : mulAbelianCocycles₃ GroupTwo ℂˣ) (toricCocycle ℂ) where
  toMonoidHom := (AddMonoidHom.inl (ZMod 2) (ZMod 2)).toMultiplicative
  map_cocycle _ _ _ := rfl
  map_braid a b := by
    rw [toricCocycle_braid]
    change zsign ℂ (a.toAdd * 0) = 1
    rw [mul_zero, zsign_zero]

/-- The toric code with its twist multiplied by the sign of the first coordinate is modular. -/
theorem isModular_twist_firstSign :
    IsModular ℂ (twist (toricCocycle ℂ) ≪≫ charAut _ firstSign) := by
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rw [isModular_twist_trans_charAut_iff]
  · intro g hg
    have h1 := hg (Multiplicative.ofAdd (1, 0))
    have h2 := hg (Multiplicative.ofAdd (0, 1))
    revert h1 h2
    obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    simp only [toricCocycle_braid]
    have hne := units_neg_one_ne_one (two_ne_zero' ℂ)
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
      simp [zsign_zero, zsign_one, hne, Prod.mk_eq_zero]
  · intro g
    simp only [firstSign, MonoidHom.mk'_apply, sq, ← zsign_add]
    simp [CharTwo.add_self_eq_zero, zsign_zero]

/-- In a modular category a full, faithful linear monoidal functor from the representations of
the group with two elements may have trivial twist on its values without respecting the
braiding. -/
theorem exists_fermionInclusion :
    ∃ (θ : 𝟭 (VecG ℂ (toCocycle (toricCocycle ℂ))) ≅ 𝟭 _)
      (F : FDRep ℂ GroupTwo ⥤ VecG ℂ (toCocycle (toricCocycle ℂ))) (_ : F.Monoidal),
      IsModular ℂ θ ∧ F.Additive ∧ F.Linear ℂ ∧ F.Full ∧ F.Faithful ∧
      (∀ X, θ.hom.app (F.obj X) = 𝟙 (F.obj X)) ∧
      ∃ X Y, Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ X Y).hom ≠
        (β_ (F.obj X) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X := by
  classical
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  let _ : BraidedCategory (GradedByTwo ℂ) := braidedOfScalars 1 isAbelianMulCocycle₃_one
  obtain ⟨E, _, _, _, _⟩ := exists_repGrading ℂ
  have : (pushforward diagonalHom).Full := pushforward_full _ fun a b h => by
    exact Multiplicative.toAdd.injective (congrArg (fun p => p.toAdd.1) h)
  refine ⟨twist (toricCocycle ℂ) ≪≫ charAut _ firstSign, E ⋙ pushforward diagonalHom,
    inferInstance, isModular_twist_firstSign, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_, ?_⟩
  · intro X
    rw [Iso.trans_hom, NatTrans.comp_app, twist_hom_app, charAut_hom_app, mono_comp_mono, id_eq_mono]
    refine mono_congr (fun _ => rfl) fun i => ?_
    change ((toricCocycle ℂ).1.2 _ _ : ℂ) * (firstSign _ : ℂ) = 1
    rw [toricCocycle_braid, ← Units.val_mul]
    simp only [firstSign, MonoidHom.mk'_apply, ← zsign_add]
    change (zsign ℂ (((E.obj X).deg i).toAdd * ((E.obj X).deg i).toAdd + ((E.obj X).deg i).toAdd) : ℂ) = 1
    generalize ((E.obj X).deg i).toAdd = a
    rcases hcases a with rfl | rfl <;> simp [zsign_zero, CharTwo.add_self_eq_zero]
  · let X := E.objPreimage (single ℂ (1 : mulCocycles₃ GroupTwo ℂˣ) zmodTwoGen)
    refine ⟨X, X, fun h => units_neg_one_ne_one (k := ℂ) two_ne_zero ?_⟩
    have e := E.objObjPreimageIso (single ℂ (1 : mulCocycles₃ GroupTwo ℂˣ) zmodTwoGen)
    -- the braiding of `X` with itself is the identity
    have hX : (β_ X X).hom = 𝟙 (X ⊗ X) := by
      apply E.map_injective
      rw [← cancel_epi (Functor.LaxMonoidal.μ E X X), Functor.LaxBraided.braided, E.map_id,
        Category.comp_id]
      have hS : (β_ (single ℂ (1 : mulCocycles₃ GroupTwo ℂˣ) zmodTwoGen)
          (single ℂ (1 : mulCocycles₃ GroupTwo ℂˣ) zmodTwoGen)).hom = 𝟙 _ := by
        rw [id_eq_mono]
        exact mono_congr (he := degPreserving_prodComm _ _) (fun _ => rfl) (fun _ => rfl)
      have hE : (β_ (E.obj X) (E.obj X)).hom = 𝟙 _ := by
        rw [← cancel_mono (e.hom ⊗ₘ e.hom), ← BraidedCategory.braiding_naturality, hS,
          Category.comp_id, Category.id_comp]
      rw [hE, Category.id_comp]
    rw [hX, CategoryTheory.Functor.map_id, Category.comp_id, eq_comm, ← cancel_mono (inv (Functor.LaxMonoidal.μ (E ⋙ pushforward diagonalHom) X X)),
      Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h
    obtain ⟨j, hj⟩ := exists_deg_eq_of_iso e PUnit.unit
    have hself := braid_self_eq_one_of_braiding_self_eq_id
      ((pushforward diagonalHom).obj (E.obj X)) h j
    rw [toricCocycle_braid] at hself
    change zsign ℂ (((E.obj X).deg j).toAdd * ((E.obj X).deg j).toAdd) = 1 at hself
    rw [hj] at hself
    change zsign ℂ (1 * 1) = 1 at hself
    rwa [mul_one, zsign_one] at hself

/-- In a modular category a full, faithful linear braided functor from the representations of
the group with two elements may have a value on which the twist is not the identity. -/
theorem exists_bosonInclusion :
    ∃ (θ : 𝟭 (VecG ℂ (toCocycle (toricCocycle ℂ))) ≅ 𝟭 _)
      (F : FDRep ℂ GroupTwo ⥤ VecG ℂ (toCocycle (toricCocycle ℂ))) (_ : F.Braided),
      IsModular ℂ θ ∧ F.Additive ∧ F.Linear ℂ ∧ F.Full ∧ F.Faithful ∧
      ∃ X, θ.hom.app (F.obj X) ≠ 𝟙 (F.obj X) := by
  obtain ⟨E, _, _, _, _⟩ : ∃ (E : FDRep ℂ GroupTwo ⥤
      VecG ℂ (toCocycle (1 : mulAbelianCocycles₃ GroupTwo ℂˣ))) (_ : E.Braided),
      E.Additive ∧ E.Linear ℂ ∧ E.IsEquivalence := exists_repGrading ℂ
  have : (pushforward bosonHom.toCocycleHom).Full := pushforward_full _ fun a b h => by
    exact Multiplicative.toAdd.injective (congrArg (fun p => p.toAdd.1) h)
  refine ⟨twist (toricCocycle ℂ) ≪≫ charAut _ firstSign, E ⋙ pushforward bosonHom.toCocycleHom,
    inferInstance, isModular_twist_firstSign, inferInstance, inferInstance, inferInstance,
    inferInstance, E.objPreimage (single ℂ _ zmodTwoGen), fun h => ?_⟩
  -- then the twist would be the identity on the boson itself, where it is `-1`
  have e : _ ≅ single ℂ (toCocycle (toricCocycle ℂ)) (.ofAdd (1, 0)) :=
    (pushforward bosonHom.toCocycleHom).mapIso (E.objObjPreimageIso (single ℂ _ zmodTwoGen))
  have h1 := (twist (toricCocycle ℂ) ≪≫ charAut _ firstSign).hom.naturality e.hom
  rw [Functor.comp_obj] at h
  rw [h] at h1
  have h2 := (cancel_epi e.hom).1
    (h1.trans ((Category.id_comp e.hom).trans (Category.comp_id e.hom).symm))
  have h3 := (endScalar_twist_trans_charAut_single (toricCocycle ℂ) firstSign _).symm.trans
    ((congrArg (endScalar ℂ) h2).trans (endScalar_id ℂ (id_single_ne_zero _)))
  change (zsign ℂ (1 * 0) : ℂ) * (zsign ℂ 1 : ℂ) = 1 at h3
  norm_num [zsign_zero, zsign_one] at h3

end TensorCat.VecG

end
