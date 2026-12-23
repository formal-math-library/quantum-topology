/-
Extension of scalars in stages.
-/
import Canon.Lemmas.ModuleCat.ExtendScalarsSquare

/-!
# Extension of scalars in stages

If semilinear maps along `f` and `g` both exhibit extensions of scalars, so does their composite.
-/

open CategoryTheory

universe u

namespace ModuleCat

open ChangeOfRings

variable {A B C : CommRingCat.{u}} {f : A ⟶ B} {g : B ⟶ C} {k : A ⟶ C}

/-- The extension of the unit is the identity. -/
theorem liftAddHom_unit (f : A ⟶ B) (M : ModuleCat.{u} A) :
    liftAddHom ((extendRestrictScalarsAdj f.hom).unit.app M) = AddMonoidHom.id _ :=
  extendScalars_addHom_ext fun b m ↦ (liftAddHom_tmul _ b m).trans
    (tmul_eq_smul_extendUnitAddHom f M b m).symm

/-- The extension of the unit is bijective. -/
theorem bijective_liftAddHom_unit (f : A ⟶ B) (M : ModuleCat.{u} A) :
    Function.Bijective (liftAddHom ((extendRestrictScalarsAdj f.hom).unit.app M)) := by
  rw [liftAddHom_unit]
  exact Function.bijective_id

/-- Composites of extensions of scalars are extensions of scalars. -/
theorem bijective_liftAddHom_trans (hk : f ≫ g = k) {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} C} (φ : M ⟶ (restrictScalars f.hom).obj N)
    (ψ : N ⟶ (restrictScalars g.hom).obj P) (χ : M ⟶ (restrictScalars k.hom).obj P)
    (hχ : ∀ m, toSemilinearAddHom ψ (toSemilinearAddHom φ m) = toSemilinearAddHom χ m)
    (hφ : Function.Bijective (liftAddHom φ)) (hψ : Function.Bijective (liftAddHom ψ)) :
    Function.Bijective (liftAddHom χ) := by
  let F : (extendScalars k.hom).obj M →+ (extendScalars g.hom).obj N :=
    extendSquareAddHom (f' := g) (a := f) (b := 𝟙 C) (by rw [Category.comp_id, hk]) φ
  let i : M ⟶ (restrictScalars (𝟙 A : A ⟶ A).hom).obj M :=
    ofSemilinearAddHom (AddMonoidHom.id M) fun _ _ ↦ rfl
  let S : (extendScalars f.hom).obj M →+ (extendScalars k.hom).obj M :=
    extendSquareAddHom (f' := k) (a := 𝟙 A) (b := g) (by rw [Category.id_comp, hk]) i
  let e := AddEquiv.ofBijective _ hφ
  let η : N ⟶ (restrictScalars g.hom).obj ((extendScalars k.hom).obj M) :=
    ofSemilinearAddHom (S.comp e.symm.toAddMonoidHom) fun b n ↦ by
      obtain ⟨y, rfl⟩ := e.surjective n
      change S (e.symm (b • e y)) = g b • S (e.symm (e y))
      rw [show b • e y = e (b • y) from (liftAddHom_smul φ b y).symm, e.symm_apply_apply,
        e.symm_apply_apply]
      exact extendSquareAddHom_smul _ i b y
  have hF : ∀ z, liftAddHom ψ (F z) = liftAddHom χ z := DFunLike.congr_fun
    (show (liftAddHom ψ).comp F = liftAddHom χ from extendScalars_addHom_ext fun c m ↦
      (congrArg (liftAddHom ψ) (extendSquareAddHom_tmul _ φ c m)).trans
        ((liftAddHom_tmul ψ c _).trans ((congrArg (c • ·) (hχ m)).trans
          (liftAddHom_tmul χ c m).symm)))
  have he : ∀ m, e.symm (toSemilinearAddHom φ m) = extendUnitAddHom f M m := fun m ↦ by
    rw [AddEquiv.symm_apply_eq]
    exact ((liftAddHom_tmul φ (1 : B) m).trans (one_smul _ _)).symm
  have hηF : ∀ z, liftAddHom η (F z) = z := DFunLike.congr_fun
    (show (liftAddHom η).comp F = AddMonoidHom.id _ from extendScalars_addHom_ext fun c m ↦ by
      refine (congrArg (liftAddHom η) (extendSquareAddHom_tmul _ φ c m)).trans
        ((liftAddHom_tmul η c _).trans ?_)
      refine Eq.trans ?_ (tmul_eq_smul_extendUnitAddHom k M c m).symm
      refine congrArg (fun w : (extendScalars k.hom).obj M ↦ c • w) ?_
      refine (congrArg S (he m)).trans ((extendSquareAddHom_tmul _ i (1 : B) m).trans ?_)
      exact congrArg (fun d : C ↦ (d ⊗ₜ[A,k.hom] m : (extendScalars k.hom).obj M))
        (map_one g.hom))
  have hsurj : Function.Surjective F := fun w ↦ by
    suffices h : ∀ (c : C) (n : N), ∃ z, F z = c ⊗ₜ[B,g.hom] n by
      induction w using TensorProduct.induction_on with
      | zero => exact ⟨0, map_zero F⟩
      | tmul c n => exact h c n
      | add w w' hw hw' =>
        obtain ⟨z, rfl⟩ := hw
        obtain ⟨z', rfl⟩ := hw'
        exact ⟨z + z', map_add F z z'⟩
    intro c n
    obtain ⟨y, rfl⟩ := hφ.surjective n
    refine ⟨c • S y, ?_⟩
    refine (extendSquareAddHom_smul _ φ c (S y)).trans
      (Eq.trans ?_ (tmul_eq_smul_extendUnitAddHom g N c _).symm)
    refine congrArg (fun w : (extendScalars g.hom).obj N ↦ c • w) ?_
    refine DFunLike.congr_fun (show F.comp S = (extendUnitAddHom g N).comp (liftAddHom φ) from
      extendScalars_addHom_ext fun b m ↦ ?_) y
    refine (congrArg F (extendSquareAddHom_tmul _ i b m)).trans
      ((extendSquareAddHom_tmul _ φ _ _).trans (Eq.trans ?_
        ((congrArg (extendUnitAddHom g N) (liftAddHom_tmul φ b m)).trans
          (extendUnitAddHom_smul g N b _)).symm))
    exact tmul_eq_smul_extendUnitAddHom g N (g b) (toSemilinearAddHom φ m)
  refine ⟨fun z z' h ↦ ?_, fun p ↦ ?_⟩
  · rw [← hF, ← hF] at h
    exact (hηF z).symm.trans ((congrArg (liftAddHom η) (hψ.injective h)).trans (hηF z'))
  · obtain ⟨w, rfl⟩ := hψ.surjective p
    obtain ⟨z, rfl⟩ := hsurj w
    exact ⟨z, (hF z).symm⟩

end ModuleCat
