/-
A smooth chain bounding a cycle of paths in the special linear group.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.LowDegreeCycles
import Canon.Lemmas.Geometry.Manifold.ClosedFormBoundary
import Canon.Lemmas.Ptolemy.Hexagon.Family
import Canon.Lemmas.SingularHomology.SmallChainMap

/-!
# Smooth caps

A cycle of smooth paths in `SL(n, ℂ)` bounds a singular chain as the first homology vanishes,
hence a chain of smooth simplices of matrices of nearly unit determinant.  Each of these extends
to the whole plane, and the retraction onto determinant one gives smooth families.

## Main results

* `Ptolemy.Family.exists_sbdry_simplices_eq`: a cycle of smooth paths is the boundary of a chain
  of smooth two-parameter families.
-/

noncomputable section

open SingularSubdivision Finsupp
open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix

set_option maxSynthPendingDepth 3

namespace Ptolemy.Family

variable {n k : ℕ}

/-- The simplex of a family, as a smooth simplex of matrices of nearly unit determinant. -/
def toSmoothSimplex (F : Family n k) :
    Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Gauge.detSlit n) k :=
  ⟨(Gauge.slInclusion n).comp F.simplex, Set.univ,
    fun x => Gauge.intoDetSlit n (F.val fun i => x i.succ), isOpen_univ, Set.subset_univ _,
    (Gauge.contMDiffOn_intoDetSlit n).comp
      (F.contDiff.comp (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ)).contMDiff.contMDiffOn
      fun _ _ => Gauge.coe_mem_detSlit n _,
    fun t => Gauge.intoDetSlit_coe n (Gauge.slInclusion n (F.simplex t))⟩

/-- A smooth simplex of matrices of nearly unit determinant, retracted onto determinant one, is
the simplex of a family. -/
theorem exists_simplex_eq_slRetraction_comp
    (σ : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Gauge.detSlit n) k) :
    ∃ F : Family n k, F.simplex = (Gauge.slRetraction n).comp ⟨σ.1, σ.continuous⟩ := by
  obtain ⟨f, hf, rfl⟩ := σ.exists_eq_map_inclusion
  let A : (Fin k → ℝ) → Fin (k + 1) → ℝ := fun x => Fin.cons (1 - ∑ i, x i) x
  have hA : ContDiff ℝ ∞ A := by
    refine contDiff_pi.2 (Fin.cases ?_ fun i => ?_)
    · exact contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)
    · exact contDiff_apply ℝ ℝ i
  let G : (Fin k → ℝ) → Matrix (Fin n) (Fin n) ℂ := fun x => Gauge.unitDet n (f (A x))
  have hG : ContDiff ℝ ∞ G :=
    ((Gauge.unitDet n).smooth'.comp (hf.comp hA.contMDiff)).contDiff
  refine ⟨ofFun G hG fun x => (Gauge.unitDet n).det_eq_one _, ContinuousMap.ext fun t => ?_⟩
  refine Subtype.ext ?_
  have ht : A (coordMap k t) = t.1 := by
    refine funext (Fin.cases ?_ fun i => rfl)
    show 1 - ∑ i : Fin k, t i.succ = t 0
    rw [sub_eq_iff_eq_add]
    exact (Fin.sum_univ_succ (fun i => (t : Fin (k + 1) → ℝ) i) ▸ t.2.2).symm
  show Gauge.unitDet n (f (A (coordMap k t))) = Gauge.unitDet n (f t.1)
  rw [ht]

/-- **Smooth caps**: a cycle of smooth paths in `SL(n, ℂ)` is, exactly, the boundary of a chain of
smooth two-parameter families. -/
theorem exists_sbdry_simplices_eq {ι : Type*} [Fintype ι] (g : ι → Family n 1) (c : ι → ℤ)
    (hz : sbdry _ 0 (∑ i, c i • single (g i).simplex 1) = 0) :
    ∃ (m : ℕ) (τ : Fin m → Family n 2) (e : Fin m → ℤ),
      sbdry _ 1 (∑ j, e j • single (τ j).simplex 1) = ∑ i, c i • single (g i).simplex 1 := by
  obtain ⟨w, hw⟩ := Gauge.exists_sbdry_eq_of_sbdry_eq_zero (q := 0) (by norm_num) hz
  set s : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Gauge.detSlit n) 1 →₀ ℤ :=
    ∑ i, c i • single (g i).toSmoothSimplex 1
  have hs : Manifold.toSChain 1 s =
      push (Gauge.slInclusion n) 1 (∑ i, c i • single (g i).simplex 1) := by
    simp only [s, map_sum, map_smul, push_single]
    refine Finset.sum_congr rfl fun i _ => congrArg (c i • ·) ?_
    exact Finsupp.mapDomain_single
  obtain ⟨v, hv⟩ := Manifold.exists_chainBoundary_eq_of_retraction
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (ι := Subtype.val) (r := Gauge.intoDetSlit n)
    contMDiff_subtype_val (Gauge.detSlit n).2 (Gauge.contMDiffOn_intoDetSlit n) (fun x => x.2)
    (Gauge.intoDetSlit_coe n) (c := s) (w := push (Gauge.slInclusion n) 2 w)
    (by rw [← push_sbdry, hw, hs])
  classical
  choose F hF using exists_simplex_eq_slRetraction_comp (n := n) (k := 2)
  let en := v.support.equivFin.symm
  refine ⟨v.support.card, fun j => F (en j).1, fun j => v (en j).1, ?_⟩
  have hsum : ∑ j, v (en j).1 • single (F (en j).1).simplex (1 : ℤ) =
      push (Gauge.slRetraction n) 2 (Manifold.toSChain 2 v) := by
    rw [Equiv.sum_comp en fun σ => v σ.1 • single (F σ.1).simplex (1 : ℤ),
      Finset.sum_coe_sort v.support fun σ => v σ • single (F σ).simplex (1 : ℤ)]
    conv_rhs => rw [← v.sum_single, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← smul_single_one σ (v σ), map_smul, map_smul]
    refine congrArg (v σ • ·) ?_
    rw [show Manifold.toSChain 2 (Finsupp.single σ (1 : ℤ)) =
      Finsupp.single (⟨σ.1, σ.continuous⟩ : C(Splx 2, Gauge.detSlit n)) 1 from
        Finsupp.mapDomain_single, push_single, hF]
  rw [hsum, ← push_sbdry, Manifold.sbdry_toSChain, hv, hs]
  simp only [map_sum, map_smul, push_single, ← ContinuousMap.comp_assoc,
    Gauge.slRetraction_comp_slInclusion, ContinuousMap.id_comp]

end Ptolemy.Family
