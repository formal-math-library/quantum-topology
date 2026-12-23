/-
The automorphisms in a presentation of the Brauer–Picard group are the scalars.
-/
import Canon.Lemmas.TensorCat.Picard.ScalarAutomorphisms
import Canon.TensorCat.GradedExtension.PentagonDefect

/-!
# Scalar automorphisms of a presentation

* `TensorCat.BrauerPicardPresentation.hasScalarAutomorphisms`: `π₂` of the 2-group is `k^×`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

open FinBimodCat

/-- **`π₂` of the Brauer–Picard 2-group**: over an algebraically closed field, the automorphisms
of an equivalence of invertible bimodule categories over `C`, whose unit is simple, are the
nonzero scalars. -/
theorem BrauerPicardPresentation.hasScalarAutomorphisms [IsAlgClosed k]
    [Simple (𝟙_ C.carrier)] {P : Type*} [Category P]
    [MonoidalCategory P] (S : BrauerPicardPresentation k C P) : S.HasScalarAutomorphisms := by
  intro X Y f η
  let F : (brauerPicardClass k C).toBimod (S.obj X) ⟶ (brauerPicardClass k C).toBimod (S.obj Y) :=
    S.map f
  have hF : F.toFunctor.IsEquivalence := (S.map_isEquiv f).2
  have hX : ((brauerPicardClass k C).toBimod (S.obj X)).IsInvertible := (S.obj X).2
  obtain ⟨hFa, -, -⟩ := F.isRightExactLinear
  obtain ⟨a, key⟩ := hX.exists_eq_smul_of_isEquivalence hF η.hom
  obtain ⟨m, hm⟩ := hX.exists_not_isZero
  have hFm : 𝟙 (F.toFunctor.obj m) ≠ 0 := fun h => hm ((IsZero.iff_id_eq_zero m).2
    (F.toFunctor.map_injective (by rw [CategoryTheory.Functor.map_id, Functor.map_zero, h])))
  have ha0 : a ≠ 0 := fun h => hFm (by
    have e := key m
    rw [h, zero_smul] at e
    have e' := NatTrans.congr_app (congrArg Subtype.val η.hom_inv_id) m
    change η.hom.1.app m ≫ η.inv.1.app m = 𝟙 (F.toFunctor.obj m) at e'
    rw [e, zero_comp] at e'
    exact e'.symm)
  refine ⟨Units.mk0 a ha0, key, fun b hb => Units.ext ?_⟩
  exact smul_left_injective k hFm ((hb m).symm.trans (key m))

end TensorCat
