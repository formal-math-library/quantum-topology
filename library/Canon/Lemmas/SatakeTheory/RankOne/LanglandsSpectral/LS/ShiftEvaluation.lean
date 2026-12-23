import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Locality
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.ShiftDeformation

/-!
# The evaluation of `K ⊕ V[1]`

The extension `K ⊕ V[1]` is connective and its augmentation to `K` is bijective on `H₀`, so the
projection to `K` of its model is bijective on `H₀`.

## Main results

* `LanglandsSpectral.bijective_zeroHomologyMap_splitAugment`;
* `LanglandsSpectral.bijective_shiftEvaluation`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry CommDGAlgCat

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]

section Augmentation

variable (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]

omit [Algebra ℚ k] in
/-- The augmentation is the first component. -/
theorem fst_splitAugment (x : (squareZeroShift k T N 1).obj.carrier) :
    (splitAugment k T N 1).hom.toAlgHom x = TrivSqZeroExt.fst (R := T) (M := N) x := rfl

omit [Algebra ℚ k] in
/-- The map to the algebra is bijective on `H₀`. -/
theorem bijective_zeroHomologyMap_splitAugment :
    Function.Bijective (zeroHomologyMap (splitAugment k T N 1)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun r => ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, -, hy⟩ := Ideal.Quotient.eq_zero_iff_mem.1
      ((zeroHomologyMap_toZeroHomology (splitAugment k T N 1) a).symm.trans hr)
    have hd : (CommDGAlgCat.ofAlgebra k T).obj.d y = (0 : T) := rfl
    have hfst : TrivSqZeroExt.fst (R := T) (M := N) a.1 = 0 :=
      (fst_splitAugment T N a.1).symm.trans (hy.symm.trans hd)
    have ha : a = 0 := Subtype.ext (TrivSqZeroExt.ext (R := T) (M := N) hfst
      (a.2.1.2 (by omega)))
    rw [ha]
    exact map_zero _
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    let b : zeroCycles (squareZeroShift k T N 1) :=
      ⟨(TrivSqZeroExt.inl (R := T) (M := N) (a.1 : T) : TrivSqZeroExt T N),
        ⟨fun h => absurd rfl h, fun _ => TrivSqZeroExt.snd_inl N _⟩, rfl⟩
    refine ⟨CommDGAlgCat.toZeroHomology _ b, (zeroHomologyMap_toZeroHomology _ b).trans ?_⟩
    exact congrArg (CommDGAlgCat.toZeroHomology (CommDGAlgCat.ofAlgebra k T))
      (Subtype.ext ((fst_splitAugment T N b.1).trans (TrivSqZeroExt.fst_inl N _)))

end Augmentation

variable {K : CommAlgCat.{u} k} {V : Type u} [AddCommGroup V] [Module k V] [Module K V]
  [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [IsScalarTower k K V]

omit [Algebra ℚ k] in
/-- `K ⊕ V[1]` is connective. -/
theorem eq_zero_of_neg_shift (m : ℤ) (hm : m < 0)
    (a : (squareZeroShift k K V 1).obj.carrier)
    (ha : a ∈ (squareZeroShift k K V 1).obj.deg m) : a = 0 :=
  TrivSqZeroExt.ext (ha.1 hm.ne) (ha.2 (by omega))

/-- The projection of the model of `K ⊕ V[1]` is bijective on `H₀`. -/
theorem bijective_shiftEvaluation :
    Function.Bijective (shiftEvaluation (k := k) K V) := by
  have h₁ : Function.Bijective
      (zeroHomologyMap (DerivedGeometry.resolutionProj (squareZeroShift k K V 1))) :=
    bijective_zeroHomologyMap_of_isHomologyBijective
      (isHomologyBijective_of_surjective _ (surjective_resolutionProj _ eq_zero_of_neg_shift)
        (resolutionProj_exists_primitive _))
  unfold shiftEvaluation
  rw [zeroHomologyMap_comp]
  exact (zeroHomologyOfAlgebraEquiv k K).bijective.comp
    ((bijective_zeroHomologyMap_splitAugment (k := k) K V).comp h₁)

end SatakeTheory.RankOne.LanglandsSpectral

end
