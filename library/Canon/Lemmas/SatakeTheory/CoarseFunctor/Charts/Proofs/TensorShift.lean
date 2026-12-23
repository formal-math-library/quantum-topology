import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AffineProjection
import Canon.Lemmas.InfinityCat.Stable.SuspensionFamily
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourInstances
import Canon.Lemmas.SatakeTheory.Existence.Pairs.MemberSums
import Canon.Lemmas.SatakeTheory.Tori.Mates.TensorFamilies

/-!
# Tensor products with shifts of sheaves

The tensor product with a shift of a sheaf is the shift of the tensor product, naturally in the
other sheaf.

## Main results

* `SatakeTheory.nonempty_tensorLeft_iso`: tensor products on homotopy categories.
* `SatakeTheory.nonempty_tensorLeft_shift`: tensor products with shifts.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne
  MonoidalCategory CartesianMonoidalCategory SSet InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory Simplicial InfinityFoundations
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

section Shift

variable {V : Type*} [Category* V] [MonoidalCategory V] [HasShift V ℤ]

/-- Shifts of tensor products are tensor products with shifts, if this holds for the shift by
one. -/
theorem nonempty_tensorLeft_shift_of_one
    (h : ∀ K : V, Nonempty (tensorLeft K ⋙ shiftFunctor V (1 : ℤ) ≅ tensorLeft (K⟦(1 : ℤ)⟧)))
    (K : V) (n : ℤ) : Nonempty (tensorLeft K ⋙ shiftFunctor V n ≅ tensorLeft (K⟦n⟧)) := by
  have hadd {a b : ℤ} (ha : ∀ K : V, Nonempty (tensorLeft K ⋙ shiftFunctor V a ≅ tensorLeft (K⟦a⟧)))
      (hb : ∀ K : V, Nonempty (tensorLeft K ⋙ shiftFunctor V b ≅ tensorLeft (K⟦b⟧))) (K : V) :
      Nonempty (tensorLeft K ⋙ shiftFunctor V (a + b) ≅ tensorLeft (K⟦a + b⟧)) := by
    obtain ⟨i⟩ := ha K
    obtain ⟨j⟩ := hb (K⟦a⟧)
    exact ⟨Functor.isoWhiskerLeft (tensorLeft K) (shiftFunctorAdd V a b) ≪≫
      Functor.isoWhiskerRight i (shiftFunctor V b) ≪≫ j ≪≫
        (tensoringLeft V).mapIso ((shiftFunctorAdd V a b).app K).symm⟩
  have hneg (K : V) : Nonempty (tensorLeft K ⋙ shiftFunctor V (-1 : ℤ) ≅
      tensorLeft (K⟦(-1 : ℤ)⟧)) := by
    obtain ⟨i⟩ := h (K⟦(-1 : ℤ)⟧)
    exact ⟨Functor.isoWhiskerRight ((tensoringLeft V).mapIso
      ((shiftFunctorCompIsoId V (-1 : ℤ) 1 (by simp)).app K).symm ≪≫ i.symm) _ ≪≫
        Functor.isoWhiskerLeft (tensorLeft (K⟦(-1 : ℤ)⟧))
          (shiftFunctorCompIsoId V (1 : ℤ) (-1) (by simp))⟩
  revert K
  induction n using Int.induction_on with
  | zero => exact fun K => ⟨Functor.isoWhiskerLeft (tensorLeft K) (shiftFunctorZero V ℤ) ≪≫
      (tensoringLeft V).mapIso ((shiftFunctorZero V ℤ).app K).symm⟩
  | succ n hn => exact hadd hn h
  | pred n hn => exact hadd hn hneg

end Shift

section Underlying

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {T : underlyingSSet C ⊗ underlyingSSet C ⟶ underlyingSSet C} (hT : C.IsTensorProduct T)
  (A : underlyingSSet C _⦋0⦌)

include hT in
/-- Tensoring with an object on the left, on homotopy categories. -/
theorem nonempty_tensorLeft_iso : Nonempty (underlyingToColours C ⋙
      tensorLeft ((underlyingToColours C).obj (hoObj A)) ≅
    hoValue T A ⋙ underlyingToColours C) := by
  obtain ⟨i⟩ := nonempty_tensor_families_iso hT (SSet.const A) (𝟙 (underlyingSSet C))
  have h₁ : mapHomotopyCategory ((truncation 2).map (𝟙 (underlyingSSet C))) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
  rw [h₁, mapHomotopyCategory_const] at i
  exact ⟨NatIso.ofComponents (fun M => Iso.refl _) (fun f => by simp) ≪≫ i⟩

end Underlying

section Sheaves

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}

attribute [local instance] hasShiftColours hasShift_hoQCoh

/-- **Tensoring with the suspension of a sheaf**, naturally in the other one. -/
theorem nonempty_tensorLeft_shift_one (K : ColoursQCoh hm Y) :
    Nonempty (tensorLeft K ⋙ shiftFunctor _ (1 : ℤ) ≅ tensorLeft (K⟦(1 : ℤ)⟧)) := by
  let C := underlyingSSet (qcohMonoidal hm Y)
  have hC : IsStableCategory C := isStableCategory_underlyingSSet_qcohMonoidal hm Y
  have := hC.quasicategory
  let U := hoToColours hm Y
  have : U.IsEquivalence := isEquivalence_underlyingToColours _
  let : U.CommShift ℤ := (chosenColours hm Y).commShift
  obtain ⟨T, hT⟩ := exists_tensorProduct (qcohMonoidal hm Y)
  have hT' := (preservesColimitsInEachVariable_qcoh_of_field hm Y hT).1
  obtain ⟨A, hA⟩ : ∃ A : C _⦋0⦌, hoObj A = U.objPreimage K :=
    HomotopyCategory.mk_surjective (V := (truncation 2).obj C) (U.objPreimage K)
  obtain ⟨σ, hσ⟩ := exists_suspensionSection hC
  let z := σ.app _ A
  have hz : (suspensionSource C).app _ z = A := by
    change (σ ≫ (suspensionDiagrams C).ι ≫ SSet.evalAt C (unitSquareVertex 0 0)).app _ A = A
    rw [hσ]
    rfl
  obtain ⟨i⟩ := nonempty_suspension_family_iso (T := T) (fun p =>
    (preservesSmallColimits_iff _).1 (hT' p) _ fun _ => inferInstance) (fun p x hx =>
      isZeroVertex_app_of_preservesSmallColimits (hT' p) hC.exists_zero hx) z
        (suspensionHoQCoh hm Y)
  obtain ⟨l⟩ := nonempty_tensorLeft_iso hT ((suspensionSource C).app _ z)
  obtain ⟨l'⟩ := nonempty_tensorLeft_iso hT ((suspensionTarget C).app _ z)
  let e₁ : K ≅ U.obj (hoObj ((suspensionSource C).app _ z)) :=
    (U.objObjPreimageIso K).symm ≪≫ U.mapIso (eqToIso (by rw [hz, hA]))
  let e₂ : U.obj (hoObj ((suspensionTarget C).app _ z)) ≅ K⟦(1 : ℤ)⟧ :=
    U.mapIso ((suspensionHoQCoh hm Y).app (hoObj z)).symm ≪≫ (U.commShiftIso (1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso e₁.symm
  let a : U ⋙ tensorLeft (U.obj (hoObj ((suspensionSource C).app _ z))) ⋙
      shiftFunctor _ (1 : ℤ) ≅ U ⋙ tensorLeft (U.obj (hoObj ((suspensionTarget C).app _ z))) :=
    Functor.isoWhiskerRight l (shiftFunctor _ (1 : ℤ)) ≪≫
      Functor.isoWhiskerLeft (hoValue T _) (U.commShiftIso (1 : ℤ)).symm ≪≫
        Functor.isoWhiskerRight i U ≪≫ l'.symm
  exact ⟨Functor.isoWhiskerRight ((tensoringLeft _).mapIso e₁) _ ≪≫
    ((Functor.whiskeringLeft _ _ _).obj U).preimageIso a ≪≫ (tensoringLeft _).mapIso e₂⟩

/-- **Tensor products with shifts of a sheaf** are shifts of tensor products, naturally in the other
sheaf. -/
theorem nonempty_tensorLeft_shift (K : ColoursQCoh hm Y) (n : ℤ) :
    Nonempty (tensorLeft K ⋙ shiftFunctor _ n ≅ tensorLeft (K⟦n⟧)) :=
  nonempty_tensorLeft_shift_of_one nonempty_tensorLeft_shift_one K n

end Sheaves

end SatakeTheory

end
