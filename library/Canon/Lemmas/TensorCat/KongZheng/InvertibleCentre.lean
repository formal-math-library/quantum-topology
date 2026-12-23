/-
The centre is the category of bimodule endofunctors of an invertible bimodule category.
-/
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.CentreFunctor.Linear
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.FaithfulOfFusion
import Canon.Lemmas.TensorCat.FPdimCatLowerBound
import Canon.Lemmas.TensorCat.KongZheng.EndCentre
import Canon.Lemmas.TensorCat.KongZheng.InvertibleCentreFull
import Canon.Lemmas.TensorCat.SurfaceDefects.FusionIndecomposable

/-!
# Bimodule endofunctors of invertible bimodule categories

Let `M` be an invertible bimodule category over a fusion category `C` over an algebraically
closed field of characteristic zero. Both functors from the centre of `C`, by the left and by
the right action, to the bimodule endofunctors of `M` are equivalences: they are full, so
faithful, so the endofunctors form a fusion category, whose dimension is that of the centre
because the dimension of its own centre is the square of the latter.

* `TensorCat.FinBimodCat.isEquivalence_of_full`: a full monoidal functor from a fusion
  category of the dimension of `Z(C)` to the bimodule endofunctors is an equivalence.
* `TensorCat.FinBimodCat.IsInvertible.isEquivalence_leftCentreFunctor`,
  `TensorCat.FinBimodCat.IsInvertible.isEquivalence_rightCentreFunctor`: the two equivalences.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v' u'

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : FinTensorCat.{w, w, w + 1} k} [IsFusion k C.carrier] (M : FinBimodCat k C C)

omit [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier] in
/-- The identity of the unit endofunctor of a nonzero bimodule category is not zero. -/
theorem id_tensorUnit_oppositeEndCat_ne_zero (hM : ∃ m : M.carrier, ¬ IsZero m) :
    𝟙 (𝟙_ M.oppositeEndCat) ≠ 0 := fun h =>
  hM.elim fun m hm => hm ((IsZero.iff_id_eq_zero m).2 (congrArg (fun η => η.1.app m) h))

/-- A full monoidal functor from a fusion category of the dimension of the centre to the
bimodule endofunctors of a nonzero semisimple bimodule category is an equivalence. -/
theorem isEquivalence_of_full [IsSemisimple M.carrier] (hM : ∃ m : M.carrier, ¬ IsZero m)
    {Z : Type u'} [Category.{v'} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
    [IsFusion k Z] [IsFusion k (DrinfeldCenter C.carrier)]
    (F : Z ⥤ M.oppositeEndCat) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full]
    (hdim : FPdimCat k Z = FPdimCat k (DrinfeldCenter C.carrier)) : F.IsEquivalence := by
  have hE : IsMultifusion k M.oppositeEndCat := M.isMultifusion_oppositeEndCat_large
  have hne := M.id_tensorUnit_oppositeEndCat_ne_zero hM
  have : F.Faithful := faithful_of_isFusion k F hne
  have : IsFusion k M.oppositeEndCat :=
    { toIsMultifusion := hE
      unit_end := ⟨fun a b h => smul_left_injective k hne (by
          simpa only [Algebra.algebraMap_eq_smul_one, End.one_def] using h), fun f => by
        obtain ⟨g, hg⟩ := F.map_surjective (η F ≫ f ≫ ε F)
        obtain ⟨a, ha⟩ := (IsFusion.unit_end (k := k) (C := Z)).2 g
        refine ⟨a, ?_⟩
        have hf : f = ε F ≫ F.map g ≫ η F := by rw [hg]; simp
        rw [Algebra.algebraMap_eq_smul_one, End.one_def] at ha ⊢
        rw [hf, ← ha, F.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp,
          Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]⟩ }
  have hC := IsFusion.isIndecomposable k C.carrier
  obtain ⟨hZ, hsq⟩ := M.FPdimCat_center_oppositeEndCat_large hC hC hM
  rw [DrinfeldCenter.FPdimCat_eq_sq k (C := M.oppositeEndCat), ← sq, sq_eq_sq₀
    (zero_le_one.trans (one_le_FPdimCat_of_isFusion k _))
    (zero_le_one.trans (one_le_FPdimCat_of_isFusion k _))] at hsq
  have : F.EssSurj := essSurj_of_FPdimCat_le k F (hsq.trans hdim.symm).le
  exact {}

namespace IsInvertible

variable {M}

omit [IsAlgClosed k] [CharZero k] in
/-- An invertible bimodule category over a fusion category is not zero. -/
theorem exists_not_isZero_of_isFusion (hM : M.IsInvertible) : ∃ m : M.carrier, ¬ IsZero m := by
  obtain ⟨N, ⟨cP⟩, -⟩ := hM
  obtain ⟨m, n, π, hπ⟩ := cP.exists_epi_pure (𝟙_ C.carrier : (regular C).carrier)
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  obtain ⟨_, -, -⟩ := cP.functor.isRightExactBilinear.2 n
  exact ⟨m, fun h => Simple.not_isZero (𝟙_ C.carrier)
    (@IsZero.of_epi _ _ _ _ _ π hπ ((cP.functor.functor.flip.obj n).map_isZero h))⟩

/-- **On an invertible bimodule category the left action of the centre is an equivalence** with
the category of bimodule endofunctors. -/
theorem isEquivalence_leftCentreFunctor (hM : M.IsInvertible) :
    (M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).IsEquivalence := by
  have : IsFusion k (DrinfeldCenter C.carrier) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have := hM.isSemisimple inferInstance
  have : (M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).Full :=
    ⟨fun η => hM.exists_actCenterMap η⟩
  exact M.isEquivalence_of_full hM.exists_not_isZero_of_isFusion _ rfl

/-- **On an invertible bimodule category the right action of the centre is an equivalence** with
the category of bimodule endofunctors. -/
theorem isEquivalence_rightCentreFunctor (hM : M.IsInvertible) :
    (M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).IsEquivalence := by
  have : IsFusion k (DrinfeldCenter C.carrier) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have := hM.isSemisimple inferInstance
  have : (M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).Full :=
    ⟨fun η => hM.exists_actCenterRightMap η⟩
  exact M.isEquivalence_of_full hM.exists_not_isZero_of_isFusion _ rfl

end IsInvertible

end TensorCat.FinBimodCat
