import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShiftClasses
import Canon.Lemmas.MainEquivalence.FacedProducts.Powers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.CompactMaps

/-!
# Constant sheaves that shift

The shifts of the structure sheaf of the point are the values of a monoidal functor from the natural
numbers. Tensoring a sheaf on a prestack with the inverse image of the value at `n` shifts it by
`n`.

## Main results

* `MainEquivalence.exists_isShift_left`: every object is a shift.
* `MainEquivalence.nonempty_tensor_iso_of_isSuspension`: suspensions are tensor products.
* `MainEquivalence.exists_shiftPowers`: constant sheaves that shift.
-/

universe u

open CategoryTheory MonoidalCategory SSet Simplicial InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne Opposite SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.Tori Functor.Monoidal

noncomputable section

namespace MainEquivalence

/-- Every object is a shift. -/
theorem exists_isShift_left {C : SSet.{u}} (hC : IsStableCategory C) (n : ℤ) (y : C _⦋0⦌) :
    ∃ x, IsShift C n x y :=
  let := suspensionHasShift hC
  ⟨((hoObj y)⟦-n⟧).as.as, (isShift_iff (suspensionShiftIso hC) hC n _ _).2
    ⟨(shiftFunctorCompIsoId _ (-n) n (neg_add_cancel n)).app (hoObj y)⟩⟩

variable {k : Type u} [Field k] [CharZero k]

/-- Suspensions are tensor products with the inverse image of a sheaf `X` on the point if this holds
for classes. -/
theorem nonempty_tensor_iso_of_isSuspension {X : sheafColours (point k)} {Y : Prestack k}
    (hX : Nonempty (shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) (1 : ℤ) ≅
      tensorClass (pullbackClass (toPoint Y) (toSkeleton X)))) {M N : qcohHo.obj (op Y)}
    (h : InfinityCat.IsSuspension (QCoh Y : SSet.{u + 1}) M.as.as N.as.as) :
    Nonempty ((toSheafColours Y).obj M ⊗ (colourPullback (toPoint Y)).obj X ≅
      (toSheafColours Y).obj N) := by
  obtain ⟨i⟩ := hX
  obtain ⟨j⟩ := StableHomotopy.nonempty_shift_iso (isStableCategory_qcoh Y) (n := 1)
    (x := M.as.as) (y := N.as.as) ⟨N.as.as, h, ⟨Iso.refl _⟩⟩
  obtain ⟨t⟩ := nonempty_toSheafColours_comp_tensorRight_iso ((colourPullback (toPoint Y)).obj X)
  rw [toSkeleton_colourPullback] at t
  exact ⟨t.app M ≪≫ (toSheafColours Y).mapIso (i.symm.app M ≪≫ j)⟩

/-- **Constant sheaves that shift**: a monoidal functor from the natural numbers to the invertible
sheaves on the point such that the tensor product with the inverse image of its value at `n` is the
shift by `n`, on all prestacks. -/
theorem exists_shiftPowers (k : Type u) [Field k] [CharZero k] :
    ∃ J : Discrete ℕ ⥤ sheafColours (point k), Nonempty J.Monoidal ∧
      (∀ n, ∃ E, Nonempty (E ⊗ J.obj n ≅ 𝟙_ _)) ∧
      ∀ (Y : Prestack k) (n : ℕ) (M N : qcohHo.obj (op Y)),
        IsShift (QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
          Nonempty ((toSheafColours Y).obj M ⊗
            (colourPullback (toPoint Y)).obj (J.obj ⟨n⟩) ≅ (toSheafColours Y).obj N) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨u, hu⟩ := exists_shift_iso_tensorClass k 1
  obtain ⟨X, rfl⟩ : ∃ X : sheafColours (point k), toSkeleton X = u :=
    ⟨_, toSkeleton_fromSkeleton_obj u⟩
  obtain ⟨J, ⟨_⟩, ⟨e⟩⟩ := exists_powers X
  have h (Y : Prestack k) (n : ℕ) : ∀ M N : qcohHo.obj (op Y),
      IsShift (QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
        Nonempty ((toSheafColours Y).obj M ⊗
          (colourPullback (toPoint Y)).obj (J.obj ⟨n⟩) ≅ (toSheafColours Y).obj N) := by
    let P := colourPullback (toPoint Y)
    induction n with
    | zero =>
      intro M N ⟨i⟩
      exact ⟨whiskerLeftIso _ (P.mapIso (εIso J).symm ≪≫ (εIso P).symm) ≪≫ ρ_ _ ≪≫
        (toSheafColours Y).mapIso i⟩
    | succ n ih =>
      intro M N ⟨z, hz, hzN⟩
      obtain ⟨a⟩ := nonempty_tensor_iso_of_isSuspension (hu Y) (N := hoObj z) hz
      obtain ⟨b⟩ := ih (hoObj z) N hzN
      have c : P.obj (J.obj ⟨n + 1⟩) ≅ P.obj X ⊗ P.obj (J.obj ⟨n⟩) :=
        P.mapIso (J.mapIso (eqToIso (congrArg Discrete.mk (add_comm n 1))) ≪≫
          (μIso J ⟨1⟩ ⟨n⟩).symm ≪≫ whiskerRightIso e _) ≪≫ (μIso P _ _).symm
      exact ⟨whiskerLeftIso _ c ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso a _ ≪≫ b⟩
  refine ⟨J, ⟨inferInstance⟩, fun ⟨n⟩ => ?_, h⟩
  let S := toSheafColours (point k)
  let P := colourPullback (toPoint (point k))
  have : S.IsEquivalence := Operators.isEquivalence_underlyingToColours (sheafTensor _)
  obtain ⟨O, ⟨o⟩⟩ := Functor.EssSurj.mem_essImage (F := S) (𝟙_ _)
  obtain ⟨M, hM⟩ := exists_isShift_left (isStableCategory_qcoh (point k)) n O.as.as
  obtain ⟨a⟩ := h (point k) n (hoObj M) O hM
  have hp : toPoint (point k) = 𝟙 _ := by ext1; ext1; rfl
  obtain ⟨e, -, -⟩ := exists_colourPullback_id (φ := toPoint (point k)) (ψ := toPoint (point k))
    (by rw [hp, Category.comp_id])
  exact ⟨P.obj (S.obj (hoObj M)), ⟨whiskerLeftIso _ (e.symm.app (J.obj ⟨n⟩)) ≪≫ μIso P _ _ ≪≫
    P.mapIso (a ≪≫ o) ≪≫ (εIso P).symm⟩⟩

end MainEquivalence

end
