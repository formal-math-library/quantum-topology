/-
The Frobenius–Perron Gauss sum of the Drinfeld centre of a fusion category is the global
dimension of the category.
-/
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.TensorCat.FPGauss.Basic
import Canon.Lemmas.TensorCat.FPGauss.InductionKink
import Canon.Lemmas.TensorCat.GlobalDimCenter

/-!
# The Frobenius–Perron Gauss sum of the Drinfeld centre

* `TensorCat.fpGaussSum_drinfeldCenter`: for a fusion category `A` over the complex numbers,
  with no pivotal structure, the Frobenius–Perron Gauss sum of the Drinfeld centre of `A`, a
  fusion category by `TensorCat.DrinfeldCenter.isFusion_of_isFusion_of_charZero`, is the global
  dimension of `A`.

The forgetful functor preserves Frobenius–Perron dimensions, so the dimension of a simple
object `Y` of the centre is `∑ᵢ [Y : Xᵢ] FPdim Xᵢ` over the simple objects of `A`. The closed
kink is additive, and the induction of `Xᵢ` to the centre contains `Y` with the multiplicity
`[Y : Xᵢ]`, so the sum is `∑ᵢ FPdim Xᵢ · κ(induction of Xᵢ)`. The closed kink of the induction
of `Xᵢ` is `dim Hom(Xᵢ, 𝟙) · dim A`
(`CenterInduction.forget_map_kinkTrace_id_inductionCenter`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe v u

namespace TensorCat

/-- **The Frobenius–Perron Gauss sum of the Drinfeld centre.** Let `A` be a fusion category
over the complex numbers. The Frobenius–Perron Gauss sum of the Drinfeld centre of `A`,
computed with any choice of duals of the centre, is the global dimension of `A`. -/
theorem fpGaussSum_drinfeldCenter (A : Type u) [Category.{v} A] [Preadditive A] [Linear ℂ A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear ℂ A] [RightRigidCategory A]
    [IsFusion ℂ A] [RightRigidCategory (DrinfeldCenter A)] :
    fpGaussSum (DrinfeldCenter A) = globalDim ℂ A := by
  classical
  have hZ : IsFusion ℂ (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  obtain ⟨R⟩ := IsMultitensor.rigid (k := ℂ) (C := A)
  have hC : IsFusion ℂ A := inferInstance
  have hfin : Finite (SimpleClass A) := SimpleClass.finite_of_isFiniteAbelian ℂ A
  have hfinZ : Finite (SimpleClass (DrinfeldCenter A)) :=
    SimpleClass.finite_of_isFiniteAbelian ℂ (DrinfeldCenter A)
  let _ : Fintype (SimpleClass A) := Fintype.ofFinite _
  let _ : Fintype (SimpleClass (DrinfeldCenter A)) := Fintype.ofFinite _
  have hunit : Function.Bijective (algebraMap ℂ (End (𝟙_ A))) := hC.unit_end
  have hunitZ : Function.Bijective (algebraMap ℂ (End (𝟙_ (DrinfeldCenter A)))) := hZ.unit_end
  have h1 : 𝟙 (𝟙_ A) ≠ 0 := id_ne_zero_of_bijective_algebraMap hunit
  -- the simple objects of `A` with their two-sided duals
  let ψ : ∀ a : SimpleClass A, a.out ≅ ((a.outᘁ : A)ᘁ : A) := fun a =>
    (nonempty_iso_rightDual_rightDual ℂ a.out).some
  let X' : SimpleClass A → A := fun a => (a.out)ᘁ
  let _ : ∀ a : SimpleClass A, ExactPairing (X' a) a.out := fun a => exactPairingCongrRight (ψ a)
  have hL : ∀ a : SimpleClass A, Pivotal.leftTrace a.out (X' a) (𝟙 _) =
      endScalar ℂ (quantumTraceB ((ψ a).invᘁ)) • 𝟙 _ := fun a => by
    rw [quantumTrace_mate_inv_eq_leftTrace]
    exact (endScalar_smul_id_eq hunit _).symm
  have hR : ∀ a : SimpleClass A, Pivotal.rightTrace a.out (X' a) (𝟙 _) =
      endScalar ℂ (quantumTraceB (ψ a).hom) • 𝟙 _ := fun a => by
    rw [quantumTrace_hom_eq_rightTrace]
    exact (endScalar_smul_id_eq hunit _).symm
  have e : globalDim ℂ A = ∑ a : SimpleClass A,
      endScalar ℂ (quantumTraceB ((ψ a).invᘁ)) * endScalar ℂ (quantumTraceB (ψ a).hom) := by
    rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun a _ =>
      squaredNorm_eq_mul_of_exactPairing ℂ a.out (X' a) (hL a) (hR a)
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := A)
  have : HasFiniteBiproducts A := Abelian.hasFiniteBiproducts
  have h := isSplitSemisimple_out ℂ hC
  have hY := isSplitSemisimple_out ℂ hZ
  have h0 : ∀ i : SimpleClass A, 𝟙 i.out ≠ 0 := SimpleClass.id_out_ne_zero
  have hY0 : ∀ a : SimpleClass (DrinfeldCenter A), 𝟙 a.out ≠ 0 := SimpleClass.id_out_ne_zero
  -- the closed kink, a cyclic additive function on the endomorphisms of the centre
  let τ : ∀ B : DrinfeldCenter A, (B ⟶ B) → ℂ := fun B f =>
    endScalar ℂ (kinkTrace B (Bᘁ : DrinfeldCenter A) f)
  have hτ0 : ∀ B : DrinfeldCenter A, τ B 0 = 0 := fun B => by
    change endScalar ℂ (kinkTrace B (Bᘁ : DrinfeldCenter A) 0) = 0
    rw [kinkTrace_zero, endScalar_zero]
  have hτadd : ∀ (B : DrinfeldCenter A) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g :=
    fun B f g => by
      change endScalar ℂ (kinkTrace B (Bᘁ : DrinfeldCenter A) (f + g)) = _
      rw [kinkTrace_add, endScalar_add hunitZ]
  have hτcyc : ∀ (B B' : DrinfeldCenter A) (f : B ⟶ B') (g : B' ⟶ B),
      τ B (f ≫ g) = τ B' (g ≫ f) := fun B B' f g => by
    change endScalar ℂ (kinkTrace B (Bᘁ : DrinfeldCenter A) (f ≫ g)) = _
    rw [kinkTrace_comp_comm B (Bᘁ : DrinfeldCenter A) B' (B'ᘁ : DrinfeldCenter A) f g]
  -- the closed kink of the induction of a simple object
  have hA : ∀ i : SimpleClass A, τ (CenterInduction.inductionCenter X' i.out h) (𝟙 _) =
      (Module.finrank ℂ (i.out ⟶ 𝟙_ A) : ℂ) * globalDim ℂ A := by
    intro i
    have : Module.Finite ℂ (𝟙_ A ⟶ X' i) := IsLocallyFinite.finite_hom _ _
    have key := CenterInduction.forget_map_kinkTrace_id_inductionCenter X' i.out (X' i) h h0
      (fun j => endScalar ℂ (quantumTraceB (ψ j).hom)) hR
      ((CenterInduction.inductionCenter X' i.out h)ᘁ : DrinfeldCenter A)
    have hc := endScalar_smul_id_eq hunitZ
      (kinkTrace (CenterInduction.inductionCenter X' i.out h)
        ((CenterInduction.inductionCenter X' i.out h)ᘁ : DrinfeldCenter A) (𝟙 _))
    rw [← hc, DrinfeldCenter.forget_map_smul] at key
    have key2 : τ (CenterInduction.inductionCenter X' i.out h) (𝟙 _) • 𝟙 (𝟙_ A) =
        ((Module.finrank ℂ (i.out ⟶ 𝟙_ A) : ℂ) * globalDim ℂ A) • 𝟙 (𝟙_ A) := by
      refine key.trans ?_
      rw [e, Finset.mul_sum, Finset.sum_smul,
        DrinfeldCenter.finrank_unit_hom_eq_finrank_hom_unit ℂ i.out (X' i)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hL j, smul_smul]
      congr 1
      ring
    exact smul_id_injective ℂ h1 key2
  -- the induction of a simple object decomposes over the simple objects of the centre
  have hB : ∀ i : SimpleClass A, τ (CenterInduction.inductionCenter X' i.out h) (𝟙 _) =
      ∑ a : SimpleClass (DrinfeldCenter A),
        (Module.finrank ℂ (i.out ⟶ (DrinfeldCenter.forget A).obj a.out) : ℂ) *
          τ a.out (𝟙 _) := by
    intro i
    obtain ⟨E⟩ := hY.decomp (CenterInduction.inductionCenter X' i.out h)
    rw [E.cyclic_id_eq_sum_finrank_to_smul hY.orth hY.scalar hY0 τ hτ0 hτadd hτcyc]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [nsmul_eq_mul]
    congr 2
    exact CenterInduction.finrank_induction_hom X' h a.out
  -- the Frobenius–Perron dimensions of the simple objects of the centre
  have hG : ∀ z : SimpleClass (DrinfeldCenter A), FPdim z.out =
      ∑ x : SimpleClass A,
        (Module.finrank ℂ (x.out ⟶ (DrinfeldCenter.forget A).obj z.out) : ℝ) * FPdim x.out := by
    intro z
    have := preservesFiniteLimits_of_isSemisimple ℂ (DrinfeldCenter.forget A)
    have := preservesFiniteColimits_of_isSemisimple ℂ (DrinfeldCenter.forget A)
    rw [← FrobeniusPerron.FPdim_map_obj ℂ ℂ (DrinfeldCenter.forget A) z.out,
      FrobeniusPerron.FPdim_eq_sum_finrank_mul ℂ]
  have hU : ∑ x : SimpleClass A, (Module.finrank ℂ (x.out ⟶ 𝟙_ A) : ℝ) * FPdim x.out = 1 := by
    rw [← FrobeniusPerron.FPdim_eq_sum_finrank_mul ℂ, FrobeniusPerron.FPdim_unit ℂ]
  -- the count
  unfold fpGaussSum
  rw [finsum_eq_sum_of_fintype]
  calc ∑ a : SimpleClass (DrinfeldCenter A),
        endScalar ℂ (kinkTrace a.out (a.outᘁ : DrinfeldCenter A) (𝟙 a.out)) *
          ((FPdim a.out : ℝ) : ℂ)
      = ∑ a : SimpleClass (DrinfeldCenter A), ∑ x : SimpleClass A,
          ((FPdim x.out : ℝ) : ℂ) *
            ((Module.finrank ℂ (x.out ⟶ (DrinfeldCenter.forget A).obj a.out) : ℂ) *
              τ a.out (𝟙 _)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hG a, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.ofReal_mul, Complex.ofReal_natCast]
        ring
    _ = ∑ x : SimpleClass A, ((FPdim x.out : ℝ) : ℂ) *
          τ (CenterInduction.inductionCenter X' x.out h) (𝟙 _) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hB x, Finset.mul_sum]
    _ = globalDim ℂ A *
          ((∑ x : SimpleClass A,
            (Module.finrank ℂ (x.out ⟶ 𝟙_ A) : ℝ) * FPdim x.out : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hA x, Complex.ofReal_mul, Complex.ofReal_natCast]
        ring
    _ = globalDim ℂ A := by
        rw [hU, Complex.ofReal_one, mul_one]

end TensorCat
