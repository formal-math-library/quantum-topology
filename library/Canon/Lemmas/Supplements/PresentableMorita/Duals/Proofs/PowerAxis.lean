import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.Middle
import Canon.Lemmas.InfinityCat.CutAxis
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyDiagrams
import Canon.Lemmas.PointedMorita.Proofs.AlgebraChains

/-!
# The axes of the powers of a symmetric monoidal infinity-category

The power of a symmetric monoidal infinity-category with one tensor product is the part of that with
`n` tensor products that lies over an axis.

## Main results

* `Supplements.middleBase_one`
* `Supplements.exists_isPullback_deltaPower_axis`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat InfinityCat Checks.MoritaMapping

noncomputable section

namespace Supplements

/-- The part with first coordinate `[1]` is the second axis. -/
theorem middleBase_one : middleBase.{u} 1 = NDelta.incl.{u} 1 := by
  rw [middleBase, intervalBase, ← Category.assoc, IsIso.comp_inv_eq, lift_whiskerRight,
    SSet.const_comp]
  have h₁ : DeltaN.incl.{u} (1 : Fin 2) ⋙ DeltaN.head 1 =
      (Functor.const _).obj (DeltaN.of fun _ => ⦋1⦌) := DeltaN.functor_ext fun j => by
    obtain rfl := Subsingleton.elim j 0
    rfl
  have h₂ : DeltaN.incl.{u} (1 : Fin 2) ⋙ DeltaN.tail 1 = 𝟭 _ := DeltaN.functor_ext fun j => by
    obtain rfl := Subsingleton.elim j 0
    rfl
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst]
    refine Eq.trans ?_ (congrArg (fun F : DeltaN.{u} 1 ⥤ DeltaN.{u} 1 => nerveMap F.op) h₁).symm
    ext d x
    rfl
  · rw [lift_snd]
    exact (congrArg (fun F : DeltaN.{u} 1 ⥤ DeltaN.{u} 1 => nerveMap F.op) h₂).symm

/-- A product with a map is a base change. -/
theorem isPullback_whiskerLeft_snd (X : SSet.{u}) {B B' : SSet.{u}} (φ : B ⟶ B') :
    IsPullback (X ◁ φ) (snd X B) (snd X B') φ :=
  .mk' (whiskerLeft_snd _ _) (fun T a b h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _
    (by simpa using congrArg (· ≫ fst _ _) h₁) h₂) fun T a b h =>
      ⟨lift (a ≫ fst _ _) b, CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [h]),
        lift_snd _ _⟩

variable {V : SSet.{u}} (q : V ⟶ NFin.{u}) {n : ℕ} (k : Fin n) (m : SegalGamma)

/-- The cells over an axis are those of one direction. -/
theorem whiskerLeft_incl_comp_gammaBase :
    gammaUnder.{u}.obj (op m) ◁ NDelta.incl.{u} k ≫ gammaBase.{u} n m = gammaBase.{u} 1 m :=
  congrArg (fun F => nerveProd (Under (FinPtd.ofGamma.{u}.obj m)) (DeltaN.{u} 1)ᵒᵖ ≫
    nerveMap ((Under.forget (FinPtd.ofGamma.{u}.obj m)).prod F ⋙ FinPtd.smash))
      (DeltaN.incl_op_comp_cut.{u} k)

/-- The power with one tensor product is the part of the power with `n` tensor products over an
axis. -/
theorem deltaPower_one_eq_preimage : deltaPower q 1 m =
    (deltaPower q n m).preimage (_ ◁ NDelta.incl.{u} k) := by
  have e : NDelta.incl.{u} k ≫ MonoidalClosed.curry (gammaBase.{u} n m) =
      MonoidalClosed.curry (gammaBase.{u} 1 m) := by
    rw [← MonoidalClosed.curry_natural_left, whiskerLeft_incl_comp_gammaBase]
  let φ := (ihom (gammaUnder.{u}.obj (op m))).obj V ◁ NDelta.incl.{u} k
  have h₁ : φ ≫ fst _ _ = fst _ _ := whiskerLeft_fst _ _
  have h₂ : φ ≫ snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} n m) =
      snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} 1 m) := by
    rw [← e]
    exact whiskerLeft_snd_assoc _ _ _
  have key (S : ((ihom (gammaUnder.{u}.obj (op m))).obj V).Subcomplex) :
      eqLocus (fst _ _ ≫ (ihom (gammaUnder.{u}.obj (op m))).map q)
          (snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} 1 m)) ⊓ S.preimage (fst _ _) =
        (eqLocus (fst _ _ ≫ (ihom (gammaUnder.{u}.obj (op m))).map q)
          (snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} n m)) ⊓
            S.preimage (fst _ _)).preimage φ := by
    rw [← h₂, ← h₁, Category.assoc]
    rfl
  exact key _

/-- **The power with one tensor product is the part over an axis**, with the same values. -/
theorem exists_isPullback_deltaPower_axis :
    ∃ t : (deltaPower q 1 (1 : ℕ) : SSet.{u}) ⟶ (deltaPower q n (1 : ℕ) : SSet.{u}),
      IsPullback t (deltaPower.proj q 1 (1 : ℕ)) (deltaPower.proj q n (1 : ℕ)) (NDelta.incl.{u} k) ∧
        t ≫ powerValue q n = powerValue q 1 := by
  have h := deltaPower_one_eq_preimage q k (1 : ℕ)
  let t : (deltaPower q 1 (1 : ℕ) : SSet.{u}) ⟶ (deltaPower q n (1 : ℕ) : SSet.{u}) :=
    Subcomplex.lift ((deltaPower q 1 (1 : ℕ)).ι ≫ _ ◁ NDelta.incl.{u} k) (by
      rintro d _ ⟨x, rfl⟩
      exact (congrArg (fun A : Subcomplex _ => x.1 ∈ A.obj d) h).mp x.2)
  have ht : t ≫ (deltaPower q n (1 : ℕ)).ι = (deltaPower q 1 (1 : ℕ)).ι ≫ _ ◁ NDelta.incl.{u} k :=
    Subcomplex.lift_ι _ _
  refine ⟨t, (isPullback_of_eq_preimage h ht).flip.paste_vert (isPullback_whiskerLeft_snd _ _), ?_⟩
  have e (z : (gammaUnder.{u}.obj (op ((1 : ℕ) : SegalGamma))) _⦋0⦌) :
      t ≫ lift (SSet.const z) (𝟙 _) = lift (SSet.const z) (𝟙 _) ≫ _ ◁ t := by
    rw [comp_lift, SSet.comp_const, Category.comp_id, lift_whiskerLeft, Category.id_comp]
  rw [powerValue, powerValue, reassoc_of% e, ← MonoidalClosed.uncurry_natural_left,
    reassoc_of% ht, whiskerLeft_fst]

end Supplements

end
