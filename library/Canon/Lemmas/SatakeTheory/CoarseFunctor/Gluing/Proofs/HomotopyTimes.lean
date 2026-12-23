import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.EvaluationAtPoint

/-!
# Homotopies of maps of prestacks times a prestack

A homotopy of maps of prestacks gives one of their products with the identity of a prestack.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.homotopyTimes`: the homotopy.
* `SatakeTheory.CoarseFunctor.lift_const_homotopyTimes`: its ends.
* `SatakeTheory.CoarseFunctor.atPoint_homotopyTimes`: its restriction to a point of the factor.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A value of a restricted homotopy. -/
theorem lift_const_whiskerRight {K L M : SSet.{u}} (a : K ⟶ L) (h : L ⊗ Δ[1] ⟶ M)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 K) (SSet.const v) ≫ a ▷ Δ[1] ≫ h = a ≫ lift (𝟙 L) (SSet.const v) ≫ h := by
  rw [lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, Category.comp_id, comp_const]

variable {k : Type u} [CommRing k] {S Y : Prestack k} (C : Prestack k)
  {h : S.points ⊗ Δ[1] ⟶ Y.points} (hh : h ≫ Y.proj = fst _ _ ≫ S.proj)

/-- A homotopy of maps of prestacks, times a prestack. -/
def homotopyTimes : (prod S C).points ⊗ Δ[1] ⟶ (prod Y C).points :=
  pullback.lift (pullback.fst S.proj C.proj ▷ Δ[1] ≫ h) (fst _ _ ≫ pullback.snd _ _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hh).trans
      ((whiskerRight_fst_assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
        (Category.assoc _ _ _).symm))))

/-- It keeps the algebras. -/
theorem homotopyTimes_proj :
    homotopyTimes C hh ≫ (prod Y C).proj = fst _ _ ≫ (prod S C).proj := by
  refine (congrArg (_ ≫ ·) ((Hom.points_proj (prod.snd Y C)).symm)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Hom.points_proj (prod.snd S C)))

/-- Its ends. -/
theorem lift_const_homotopyTimes (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌) {e : S ⟶ Y}
    (he : lift (𝟙 _) (SSet.const v) ≫ h = Hom.points e) :
    lift (𝟙 _) (SSet.const v) ≫ homotopyTimes C hh = Hom.points (prod.map e (𝟙 C)) := by
  refine pullback.hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)).trans
        (congrArg Hom.points (prod.map_fst e (𝟙 C))).symm
    refine Eq.trans ?_ (congrArg (Hom.points (prod.fst S C) ≫ ·) he)
    exact lift_const_whiskerRight (Hom.points (prod.fst S C)) h v
  · refine ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)).trans
        (congrArg Hom.points ((prod.map_snd e (𝟙 C)).trans (Category.comp_id _))).symm
    exact (lift_fst_assoc _ _ _).trans (Category.id_comp _)

/-- Over the points with a given second entry it is the homotopy. -/
theorem atPoint_homotopyTimes (x : point k ⟶ C) :
    Hom.points (atPoint S x) ▷ Δ[1] ≫ homotopyTimes C hh = h ≫ Hom.points (atPoint Y x) := by
  have e : ∀ Z : Prestack k, Hom.points (toPoint Z ≫ x) = Z.proj ≫ Hom.points x := fun Z =>
    congrArg (· ≫ Hom.points x) ((Category.comp_id _).symm.trans (Hom.points_proj (toPoint Z)))
  refine pullback.hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)).trans
      ((Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (congrArg Hom.points
        (prod.lift_fst (𝟙 Y) (toPoint Y ≫ x)))).trans (Category.comp_id _))).symm
    refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
    refine (congrArg (fun m => m ▷ Δ[1] ≫ h) (congrArg Hom.points
      (prod.lift_fst (𝟙 S) (toPoint S ≫ x)))).trans ?_
    exact (congrArg (· ≫ h) (id_whiskerRight _ _)).trans (Category.id_comp _)
  · refine ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)).trans
      ((Category.assoc _ _ _).trans (congrArg (h ≫ ·) (congrArg Hom.points
        (prod.lift_snd (𝟙 Y) (toPoint Y ≫ x))))).symm
    refine (whiskerRight_fst_assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (congrArg Hom.points
      (prod.lift_snd (𝟙 S) (toPoint S ≫ x)))).trans ?_
    rw [e, e]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Hom.points x) hh.symm).trans
      (Category.assoc _ _ _))

end SatakeTheory.CoarseFunctor

end
