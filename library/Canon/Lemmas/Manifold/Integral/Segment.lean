/-
Integrals over points and over a segment.
-/
import Canon.Lemmas.Manifold.Integral.BoundaryStokes
import Canon.Lemmas.Manifold.OrientedBoundarySum
import Canon.Manifold.Integral

/-!
# Integrals over points and over a segment

* `Manifold.integral_eq_sum_of_zero_dim`: over a finite manifold of dimension zero the integral of
  a function is the sum of its values with the signs of the points.
* `Manifold.integral_endpoints`: over the end points of a segment it is the difference of the two
  values.
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X]
  [IsManifold (𝓡 0) ∞ X] [T2Space X] [Fintype X]

/-- The sign of the empty frame at a point. -/
theorem frameSign_euclidean_zero (u : EuclideanSpace ℝ (Fin 0))
    (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))) → EuclideanSpace ℝ (Fin 0)) :
    frameSign ((Orientation.euclidean 0).toFun u) v = 1 ∧
      frameSign (-(Orientation.euclidean 0).toFun u) v = -1 := by
  have : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
    rw [finrank_euclideanSpace_fin]
    infer_instance
  set b := finBasis ℝ (EuclideanSpace ℝ (Fin 0))
  have hb := Orientation.orientation_eq_euclidean_zero b u
  have hbv : ⇑b = v := funext fun i => isEmptyElim i
  constructor
  · exact if_pos ⟨b, hbv, hb⟩
  · refine if_neg ?_
    rintro ⟨b', -, h⟩
    exact Module.Ray.ne_neg_self _ ((Orientation.orientation_eq_euclidean_zero b' u).symm.trans h)

/-- **The integral over finitely many points.** -/
theorem integral_eq_sum_of_zero_dim (o : Orientation (𝓡 0) X)
    (α : (x : X) → TangentSpace (𝓡 0) x [⋀^Fin 0]→L[ℝ] ℝ) :
    integral (𝓡 0) o α =
      ∑ x, frameSign (o.toFun x) (chartFrame (𝓡 0) x x) * α x (fun i => i.elim0) := by
  classical
  have h0 : 0 = finrank ℝ (EuclideanSpace ℝ (Fin 0)) := finrank_euclideanSpace_fin.symm
  have : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by rw [← h0]; infer_instance
  rw [integral, dif_pos h0, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  set e := extChartAt (𝓡 0) c
  have hs : ∀ x ∈ e.source, x = c := fun x hx =>
    e.injOn hx (mem_extChartAt_source c) (Subsingleton.elim _ _)
  have hone : (chartPartition (𝓡 0) X).1 c c = 1 := by
    rw [← (chartPartition (𝓡 0) X).1.sum_eq_one (mem_univ c), finsum_eq_single _ c fun d hd => ?_]
    by_contra hne
    have hd' : c ∈ (chartAt (EuclideanSpace ℝ (Fin 0)) d).source :=
      (chartPartition (𝓡 0) X).2 d (subset_tsupport _ hne)
    rw [← extChartAt_source (𝓡 0)] at hd'
    exact hd ((extChartAt (𝓡 0) d).injOn (mem_extChartAt_source d) hd' (Subsingleton.elim _ _))
  have ht : e.target = univ :=
    eq_univ_of_forall fun y => Subsingleton.elim (e c) y ▸ e.map_source (mem_extChartAt_source c)
  have hsymm : ∀ y, e.symm y = c := fun y => hs _ (e.map_target (ht ▸ mem_univ y))
  have hμ : (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).addHaar univ = 1 := by
    rw [← Basis.addHaar_self (finBasis ℝ (EuclideanSpace ℝ (Fin 0)))]
    exact congrArg _ (eq_univ_of_forall fun y =>
      Subsingleton.elim (0 : EuclideanSpace ℝ (Fin 0)) y ▸
      ⟨0, by simp, by simp⟩).symm
  set g : X → ℝ := fun z => (chartPartition (𝓡 0) X).1 c z *
    frameSign (o.toFun z) (chartFrame (𝓡 0) c z) * α z (fun i => i.elim0)
  have hv : ∀ y, (fun i => chartFrame (𝓡 0) c (e.symm y) (Fin.cast h0 i)) =
      (fun i => i.elim0 : Fin 0 → TangentSpace (𝓡 0) (e.symm y)) := fun y =>
    funext fun i => i.elim0
  simp only [hv, smul_eq_mul, ht, setIntegral_univ]
  show ∫ y, g (e.symm y) ∂_ = _
  simp only [hsymm, integral_const, measureReal_def, hμ, ENNReal.toReal_one, one_smul]
  show (chartPartition (𝓡 0) X).1 c c * _ * _ = _
  rw [hone, one_mul]

/-- **The integral over the end points of a segment.** -/
theorem integral_endpoints
    (α : (p : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) →
      TangentSpace (𝓡 0) p [⋀^Fin 0]→L[ℝ] ℝ) :
    integral (𝓡 0) ((-Orientation.euclidean 0).sum (Orientation.euclidean 0)) α =
      α (Sum.inr 0) (fun i => i.elim0) - α (Sum.inl 0) (fun i => i.elim0) := by
  classical
  have : Fintype (EuclideanSpace ℝ (Fin 0)) := Fintype.ofSubsingleton 0
  rw [integral_eq_sum_of_zero_dim, Fintype.sum_sum_type, Fintype.sum_subsingleton _ 0,
    Fintype.sum_subsingleton _ 0, sub_eq_add_neg, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (congrArg (· * _) (frameSign_euclidean_zero 0 _).1).trans (one_mul _)
  · exact (congrArg (· * _) (frameSign_euclidean_zero 0 _).2).trans (neg_one_mul _)

end Manifold
