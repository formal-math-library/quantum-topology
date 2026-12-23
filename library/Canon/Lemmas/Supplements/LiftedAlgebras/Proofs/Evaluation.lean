import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.CartesianSquares
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Values

/-!
# Lifted algebras as composite algebras with a point

## Main results

* `Supplements.IsMonoidalFibration.isCartesianSquare_pointAt`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

namespace Supplements.IsMonoidalFibration

variable {n : ℕ} {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (h : IsMonoidalFibration q w)
  (k : SegalGamma) (I : Fin n → SimplexCategory)

include h in
/-- Composite algebras form an infinity-category. -/
theorem quasicategory_composite : SSet.Quasicategory (composite q k I) := by
  have := innerFibration_deltaPower_proj (n := n) h.base k
  exact quasicategory_inf_fullSubcomplex _ _

/-- Lifted algebras form an infinity-category. -/
theorem quasicategory_lifted : SSet.Quasicategory (h.lifted k I) := by
  have := innerFibration_deltaPower_proj (n := n) h.total k
  exact quasicategory_inf_fullSubcomplex _ _

include h in
/-- The base is an infinity-category. -/
theorem quasicategory_base : SSet.Quasicategory V := by
  have := h.base.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{u} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u}))
  exact SSet.quasicategory_of_innerFibration q

/-- The value of the algebra without points is that below the point. -/
theorem forgetAlg_comp_pointAt (v : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋0⦌) :
    h.forgetAlg k I ≫ pointAt v = pointAt v ≫ w := by
  rw [comp_pointAt, ← Category.id_comp (h.forgetAlg k I), algFamily_comp_forgetAlg,
    ← Category.assoc, pointAt]

/-- Lifts of a composite algebra are points of its value at an initial vertex of its shape. -/
theorem rlp_lift_pointAt {v : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋0⦌}
    (hv : IsStronglyInitial v) : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.lift (f := w) (pointAt v) (h.forgetAlg k I)
        (h.forgetAlg_comp_pointAt k I v).symm) := by
  refine fun K L i (hi : Mono i) => ⟨fun {a b} s => ?_⟩
  obtain ⟨l, hl, hlb, hlx⟩ := h.exists_lift_forgetAlg k I hv i a (b ≫ pullback.snd _ _)
    (b ≫ pullback.fst _ _)
    (by rw [← Category.assoc, ← s.w, Category.assoc, pullback.lift_snd])
    (by rw [Category.assoc, pullback.condition, Category.assoc])
    (by rw [← Category.assoc, ← s.w, Category.assoc, pullback.lift_fst])
  exact ⟨⟨l, hl, pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hlx])
    (by rw [Category.assoc, pullback.lift_snd, hlb])⟩⟩

/-- **A lifted algebra is a composite algebra with a point** of its value at an initial vertex of
its shape. -/
theorem isCartesianSquare_pointAt {v : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋0⦌}
    (hv : IsStronglyInitial v) :
    IsCartesianSquare (pointAt v) (h.forgetAlg k I) w (pointAt v) := by
  have := h.quasicategory_base
  have := h.quasicategory_composite k I
  have := h.quasicategory_lifted k I
  have hw := isIsofibration_of_isCoCartesianFibration h.fibration
  have sq := IsPullback.of_hasPullback w (pointAt v : composite q k I ⟶ V)
  have := (hw.of_isPullback sq).1
  have := (IsCartesianSquare.of_isPullback sq hw).comp_isEquivalence
    (isEquivalence_of_trivialFibration _ fun m => h.rlp_lift_pointAt k I hv _
      (MorphismProperty.monomorphisms.infer_property _))
  rwa [pullback.lift_fst, pullback.lift_snd] at this

end Supplements.IsMonoidalFibration

end
