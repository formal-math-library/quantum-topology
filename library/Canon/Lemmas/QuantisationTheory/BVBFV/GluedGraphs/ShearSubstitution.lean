/-
A shear of residual coordinates as a substitution of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.WitnessAverage
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualShear

/-!
# A shear as a substitution

The shear of the coordinates of a space of residual fields is, on formal functions, the
substitution of the matrix which is the identity plus the matrix of the shear on each component.

## Main results

* `QuantisationTheory.BVBFV.comap_shearMap_eq_substitutionMap`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W : ResidualSpace P}
  {h : Matrix W.Res W.Res ℝ}

/-- **A shear is the substitution of the identity plus the matrix of the shear.** -/
theorem comap_shearMap_eq_substitutionMap (hdeg : ∀ r u, W.deg r ≠ W.deg u → h r u = 0)
    {F : List (W.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (l : List (W.gaugeData.variables ι).Point) :
    comap (shearMap (G := W.gaugeData) ι h) F l =
      comap (substitutionMap (W := W) (W' := W) (componentMatrix ι
        fun b => (1 + shearMatrix (G := W.gaugeData) h b : Matrix W.Res W.Res ℝ))) F l := by
  induction l generalizing F with
  | nil => exact (comap_nil _ _).trans (comap_nil _ _).symm
  | cons x l ih =>
    rw [comap_cons, comap_cons]
    simp only [fun z => ih (insertion_mem hF z)]
    obtain ⟨⟨b, i, r⟩ | a, v⟩ := x
    · change ℝ at v
      set A : Bool × ι × W.Res → Bool × ι × W.Res → ℝ := componentMatrix ι
        fun b => (1 + shearMatrix (G := W.gaugeData) h b : Matrix W.Res W.Res ℝ) with hA
      set T := fun (y : Bool × ι × W.Res) (t : ℝ) => comap (substitutionMap A)
        (insertion (⟨Sum.inl y, t⟩ : (W.gaugeData.variables ι).Point) F) l
      have hT : ∀ y t, T y (t * v) = algebraMap ℝ StateRing t * T y v := fun y t => by
        simp only [T]
        rw [show insertion (⟨Sum.inl y, t * v⟩ : (W.gaugeData.variables ι).Point) F =
            algebraMap ℝ StateRing t •
              insertion (⟨Sum.inl y, v⟩ : (W.gaugeData.variables ι).Point) F from
          funext fun k => (hF.2.1 [] k (Sum.inl y) t v).trans (Algebra.smul_def _ _), comap_smul]
        rfl
      have hA0 : ∀ y, coordinateDegree W.deg y ≠ coordinateDegree W.deg (b, i, r) →
          A (b, i, r) y = 0 := fun y hy => componentMatrix_eq_zero (fun k t u hu => by
            show (1 : Matrix W.Res W.Res ℝ) t u + shearMatrix (G := W.gaugeData) h k t u = 0
            rw [shearMatrix_eq_zero (G := W.gaugeData) h hdeg k (Ne.symm hu),
              Matrix.one_apply_ne (fun e => hu (congrArg W.deg e.symm)), add_zero]) hy
      erw [substitutionMap_apply_inl A (b, i, r) v]
      simp only [GradedMap.apply, shearMap, List.map_cons, List.map_map, List.sum_cons,
        Function.comp_def]
      erw [Finset.sum_map_toList, Finset.sum_map_toList]
      symm
      refine (Finset.sum_filter_of_ne fun y _ hy => by_contra fun hd => hy ?_).trans ?_
      · show T y (A (b, i, r) y * v) = 0
        rw [hT, hA0 y hd, map_zero, zero_mul]
      show ∑ y, T y (A (b, i, r) y * v) = T (b, i, r) v +
        ∑ u ∈ Finset.univ.filter (fun u => W.gaugeData.deg u = W.gaugeData.deg r),
          T (b, i, u) (shearMatrix (G := W.gaugeData) h b r u * v)
      simp only [hT]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b, Fintype.sum_prod_type,
        Finset.sum_eq_single i]
      · rw [Finset.sum_filter_of_ne fun u _ hu => by_contra fun hd => hu (by
          rw [shearMatrix_eq_zero (G := W.gaugeData) h hdeg b (Ne.symm hd), map_zero,
            zero_mul])]
        simp [hA, componentMatrix, map_add, add_mul, Finset.sum_add_distrib, Matrix.one_apply]
      · exact fun j _ hj => Finset.sum_eq_zero fun u _ => by
          simp [hA, componentMatrix, Ne.symm hj]
      · exact fun hm => absurd (Finset.mem_univ _) hm
      · exact fun k' _ hk => Finset.sum_eq_zero fun u _ => by
          simp [hA, componentMatrix, Ne.symm hk]
      · exact fun hm => absurd (Finset.mem_univ _) hm
    · rfl

end QuantisationTheory.BVBFV
