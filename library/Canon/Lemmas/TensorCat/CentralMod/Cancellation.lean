import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.CentralMod.Central
import Canon.Lemmas.TensorCat.CentralMod.Connected
import Canon.Lemmas.TensorCat.ComponentCenter
import Canon.Lemmas.TensorCat.ComponentFPdimBound
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.UnitComponentFamily
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful
import Canon.TensorCat.Functor

/-!
# Cancellation of a connected étale algebra in a Drinfeld centre

Let `L` be a connected étale algebra of the Drinfeld centre of a fusion category `A` over an
algebraically closed field of characteristic zero, `X` a braided fusion category with trivial
Müger centre and `G : X ⥤ Z(A)` a braided linear functor whose values centralize `L`.  The
modules over `L₀`, the underlying algebra of `L`, form a multifusion category `Rep_A(L)`, and a
diagonal component `A'` of it is a fusion category with `FPdim A' * FPdim L = FPdim A`
(`TensorCat.CentralMod.exists_component`).  The composite `X ⥤ Z(Rep_A(L)) ⥤ Z(A')` is fully
faithful, so `X` is the centre of `A'` as soon as `FPdim X * (FPdim L)² = (FPdim A)²`
(`TensorCat.CentralMod.exists_isBraidedEquivalent_drinfeldCenter`).  This is the cancellation
of Drinfeld centres in the Witt group of Davydov, Müger, Nikshych and Ostrik, §5.1.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module CategoryTheory.Semisimple
open scoped CategoryTheory.Obj

universe w v u v₁ u₁

noncomputable section

namespace TensorCat

namespace CentralMod

open DrinfeldCenter

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {A : Type u} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [IsFusion k A] (L : DrinfeldCenter A) [MonObj L] [IsCommMonObj L]

/-- **A component of the modules over a connected étale algebra of the centre.**  Some direct
summand of the unit object of the modules over a connected étale algebra `L` of the centre of a
fusion category `A` is simple and has as diagonal component a fusion category of dimension
`FPdim A / FPdim L`. -/
theorem exists_component (hL : IsCondensable k L) :
    ∃ (U : ProjMod ((forget A).obj L)) (R : Retract U (𝟙_ (ProjMod ((forget A).obj L))))
      (_ : IsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory),
      FPdimCat k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory * FPdim L =
        FPdimCat k A := by
  classical
  have hM : IsMultifusion k (ProjMod ((forget A).obj L)) :=
    isMultifusion L k (forget_isSeparableAlgebra L hL.2.1)
  have hfinA : Finite (SimpleClass A) := SimpleClass.finite_of_isFiniteAbelian k A
  let _ : Fintype (SimpleClass A) := Fintype.ofFinite _
  have := IsLocallyFinite.hasKernels k A
  have hZA : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  obtain ⟨n, c, horth, hsum, -⟩ := exists_fin_unitComponent k (C := ProjMod ((forget A).obj L))
  let R : ∀ j : Fin n, Retract (c j).obj (𝟙_ (ProjMod ((forget A).obj L))) := fun j =>
    (c j).retract
  have hR : ∀ j, (R j).r ≫ (R j).i = (c j).idem := fun j => (c j).π_comp_ι
  have hsimple : ∀ j, Simple (c j).obj := fun j => (c j).simple_obj k
  have hone : regularWeight k (free L) (𝟙_ (ProjMod ((forget A).obj L))) = FPdim L := by
    let _ := IsLocallyFinite.toAbelian k A
    have := preservesFiniteLimits_of_isSemisimple k (forget A)
    have := preservesFiniteColimits_of_isSemisimple k (forget A)
    rw [regularWeight_eq_sum, ← FrobeniusPerron.FPdim_map_obj k k (forget A) L,
      FrobeniusPerron.FPdim_eq_sum_finrank_mul k]
    exact Finset.sum_congr rfl fun a _ => by
      rw [(freeHomEquiv L k a.out).finrank_eq, mul_comm]
  have hn : Nonempty (Fin n) := by
    by_contra hn
    have hempty : IsEmpty (Fin n) := not_nonempty_iff.1 hn
    have h0 : IsZero (𝟙_ (ProjMod ((forget A).obj L))) := by
      rw [IsZero.iff_id_eq_zero, ← hsum, Finset.univ_eq_empty, Finset.sum_empty]
    have h1 : finrank k (𝟙_ (DrinfeldCenter A) ⟶ L) = 1 := hL.2.2
    have h2 := one_ne_zero_of_finrank_eq_one k h1
    refine h2 (DrinfeldCenter.hom_ext ?_)
    have h3 : Subsingleton (𝟙_ A ⟶ (forget A).obj L) :=
      (freeHomEquiv L k (𝟙_ A)).symm.toEquiv.subsingleton_congr.2
        ⟨fun f g => h0.eq_of_tgt f g⟩
    exact h3.elim _ _
  obtain ⟨i⟩ := hn
  have hfus : IsFusion k
      (componentSubcategory ((R i).r ≫ (R i).i) ((R i).r ≫ (R i).i)).FullSubcategory :=
    isFusion_component k (R i) (hsimple i)
  refine ⟨(c i).obj, R i, hfus, ?_⟩
  rw [← hone]
  exact FPdimCat_component_mul_regularWeight_unit k (free L)
    (fun P hP => exists_finrank_free_out_ne_zero L k hP) R
    (fun a b hab => by rw [hR, hR]; exact horth a b hab) (by simp only [hR]; exact hsum)
    (fun f hff hf => eq_zero_or_eq_id_of_central L k hL.2.2 f hff hf) i

/-- **Cancellation.**  Let `L` be a connected étale algebra of the Drinfeld centre of a fusion
category `A` over an algebraically closed field of characteristic zero and `X` a braided fusion
category with trivial Müger centre with a braided linear functor to `Z(A)` whose values
centralize `L`.  If `FPdim X * (FPdim L)² = (FPdim A)²`, then `X` is braided equivalent to the
Drinfeld centre of a fusion category. -/
theorem exists_isBraidedEquivalent_drinfeldCenter (hL : IsCondensable k L)
    {X : Type u₁} [Category.{v₁} X] [Preadditive X] [Linear k X] [MonoidalCategory X]
    [BraidedCategory X] [IsFusion k X] (hX : HasTrivialMugerCenter X)
    (G : X ⥤ DrinfeldCenter A) [G.Braided] [G.Additive] [G.Linear k]
    (hG : ∀ x, Centralize (G.obj x) L)
    (hdim : FPdimCat k X * FPdim L ^ 2 = FPdimCat k A ^ 2) :
    ∃ (A' : Type (max u v)) (_ : Category.{v} A') (_ : Preadditive A') (_ : Linear k A')
      (_ : MonoidalCategory A') (_ : MonoidalPreadditive A') (_ : MonoidalLinear k A'),
      IsFusion k A' ∧ IsBraidedEquivalent k X (DrinfeldCenter A') := by
  obtain ⟨U, R, hF, hd⟩ := exists_component k L hL
  have hZ : IsFusion k
      (DrinfeldCenter (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  let Φ : X ⥤ DrinfeldCenter (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
    central G hG ⋙ componentCenter R
  have : Φ.Faithful := faithful_of_monoidal k Φ fun h => by
    have hs : Simple (𝟙_ (DrinfeldCenter
        (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)) :=
      IsFusion.simple_unit k _
    exact id_nonzero _ h
  have : Φ.Full := full_of_hasTrivialMugerCenter k Φ hX hZ.unit_end.2
  have hpos : 0 < FPdim L := by
    have hL0 : ¬ IsZero L := fun h0 => by
      have : Subsingleton (𝟙_ (DrinfeldCenter A) ⟶ L) := ⟨fun f g => h0.eq_of_tgt f g⟩
      exact zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans hL.2.2)
    have hZA : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
    exact lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k L hL0)
  have hle : FPdimCat k (DrinfeldCenter
      (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) ≤ FPdimCat k X := by
    rw [DrinfeldCenter.FPdimCat_eq_sq k]
    refine le_of_eq (mul_right_cancel₀ (pow_pos hpos 2).ne' ?_)
    rw [hdim, ← mul_pow, hd]
  have := essSurj_of_FPdimCat_le k Φ hle
  have hE : Φ.IsEquivalence := { }
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hF, Φ, inferInstance, IsTensorFunctor.of_isEquivalence Φ, hE⟩

end CentralMod

end TensorCat

end
