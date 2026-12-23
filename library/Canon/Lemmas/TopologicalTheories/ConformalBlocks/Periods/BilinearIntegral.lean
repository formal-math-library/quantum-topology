/-
The integral of a two-form of a complex curve as the integral of a density.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Coordinates
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Covector
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Energy
import Mathlib.Analysis.Complex.Isometry

/-!
# Two-forms and densities

The integral of a two-form of an oriented surface, for the charts of a complex structure, is the
integral of the density of its coefficients: cut the form into pieces supported in the charts and
integrate each piece through the inverse of its chart, which is positively oriented.

## Main results

* `FarTopology.ConformalBlocks.integral_eq_integralForm`.
-/

open Set Filter Module MeasureTheory StableMappingClass.Moduli
open BordismB Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2}

/-- The model plane of a surface, as the complex plane. -/
def planeIsometry : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- The inverse of a chart of a complex structure is smooth for the smooth structure. -/
theorem ComplexStructure.contMDiffOn_symm (C : ComplexStructure S) (e : atlas ℂ C.Curve) :
    ContMDiffOn (M' := S.carrier) 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.1.symm e.1.target :=
  contMDiffOn_symm_of_bijective (S := S) (C.contMDiffOn_chart e.1 e.2) fun y hy =>
    bijective_coordinateDifferential_of_preservesAt (C.preservesAt_chart e.1 e.2 y hy)

/-- A frame which an equivalence takes to the positive frame of the plane is positive. -/
theorem frameSign_eq_one_of_plane {V : Type*} [AddCommGroup V] [Module ℝ V] (A : V ≃ₗ[ℝ] ℂ)
    (hV : finrank ℝ V = 2) {o : _root_.Orientation ℝ V (Fin (finrank ℝ V))}
    (ho : _root_.Orientation.reindex ℝ ℂ (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ V)) A o) =
      _root_.Orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm)
        Complex.orientation)
    {v : Fin (finrank ℝ V) → V}
    (hv : ∀ i, A (v i) = Complex.orthonormalBasisOneI.toBasis (Fin.cast hV i)) :
    frameSign o v = 1 := by
  let e := Complex.orthonormalBasisOneI.toBasis
  refine if_pos ⟨(e.reindex (finCongr hV.symm)).map A.symm, funext fun i => A.injective ?_, ?_⟩
  · rw [Basis.map_apply, A.apply_symm_apply, Basis.reindex_apply, hv]
    rfl
  · have h : _root_.Orientation.map (Fin (finrank ℝ V)) A o =
        (e.reindex (finCongr hV.symm)).orientation := by
      refine (_root_.Orientation.reindex ℝ ℂ (finCongr A.finrank_eq)).injective (ho.trans ?_)
      rw [Complex.orientation, ← Basis.orientation_reindex, ← Basis.orientation_reindex]
      congr 1
      ext i
      simp [e]
    rw [Basis.orientation_map, ← h, ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]

/-- A two-form supported in a chart of a complex structure is integrated in the chart. -/
theorem integral_eq_setIntegral_chart (C : ComplexStructure S) (e : atlas ℂ C.Curve)
    {α : (x : S.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : ContinuousInCharts (𝓡 2) α) (hsupp : ∀ x, α x ≠ 0 → x ∈ e.1.source) {d : ℂ → ℝ}
    (h : ∀ x : S.carrier, x ∈ e.1.source → ∀ v : Fin 2 → TangentSpace (𝓡 2) x, α x v = d (e.1 x) *
      (conj (coordinateDifferential (X := S.carrier) e.1 x (v 0)) *
        coordinateDifferential (X := S.carrier) e.1 x (v 1)).im) :
    Manifold.integral (𝓡 2) S.orientation α = ∫ z in e.1.target, d z := by
  let L := planeIsometry
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let b₀ : OrthonormalBasis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)) :=
    (Complex.orthonormalBasisOneI.map L.symm).reindex (finCongr hn.symm)
  let b := b₀.toBasis
  have hb : b.addHaar = volume := b₀.addHaar_eq_volume
  have hLb : ∀ i, L (b i) = ![1, Complex.I] (Fin.cast hn i) := fun i => by
    simp [b, b₀, L]
  have hbI : ∀ j : Fin 2, ![1, Complex.I] j = Complex.orthonormalBasisOneI.toBasis j := by
    rw [Complex.toBasis_orthonormalBasisOneI, Complex.coe_basisOneI]
    exact fun j => rfl
  let U : Set (EuclideanSpace ℝ (Fin 2)) := L ⁻¹' e.1.target
  let g : EuclideanSpace ℝ (Fin 2) → S.carrier := fun y => e.1.symm (L y)
  have hg : ∀ y ∈ U, MDifferentiableAt (𝓡 2) (𝓡 2) g y := fun y hy =>
    (((C.contMDiffOn_symm e).contMDiffAt (e.1.open_target.mem_nhds hy)).mdifferentiableAt
      (by simp)).comp y
      L.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
  have hd : ∀ y ∈ U, ∀ v : EuclideanSpace ℝ (Fin 2),
      coordinateDifferential (X := S.carrier) e.1 (g y) (mfderiv (𝓡 2) (𝓡 2) g y v) = L v := by
    intro y hy v
    have hcd : MDifferentiableAt (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) e.1 (g y) :=
      ((C.contMDiffOn_chart e.1 e.2).contMDiffAt
        (e.1.open_source.mem_nhds (e.1.map_target hy))).mdifferentiableAt (by simp)
    have hev : ((e.1 : S.carrier → ℂ) ∘ g) =ᶠ[𝓝 y] L := by
      filter_upwards [(e.1.open_target.preimage L.continuous).mem_nhds hy] with t ht
      exact e.1.right_inv ht
    have hcomp := mfderiv_comp_apply y hcd (hg y hy) v
    refine hcomp.symm.trans ((congrArg (fun T => T v)
      (hev.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℂ)))).trans ?_)
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => T v)
      ((mfderiv_eq_fderiv (f := ⇑L) (x := y)).trans L.toContinuousLinearEquiv.fderiv))
  rw [integral_eq_setIntegral_of_null (𝓡 2) S.orientation hα hn.symm b
    (e.1.open_target.preimage L.continuous).measurableSet hg
    (fun y hy y' hy' h => L.injective (e.1.symm.injOn hy hy' h)) fun x => ?_]
  · rw [hb, ← L.measurePreserving.setIntegral_preimage_emb
      L.toHomeomorph.measurableEmbedding d e.1.target]
    refine setIntegral_congr_fun (e.1.open_target.preimage L.continuous).measurableSet fun y hy => ?_
    obtain ⟨A, hA, hAo⟩ := C.preservesAt_chart e.1 e.2 (g y) (e.1.map_target hy)
    have hsign : frameSign (S.orientation.toFun (g y))
        (fun i => mfderiv (𝓡 2) (𝓡 2) g y (b i)) = 1 := by
      refine frameSign_eq_one_of_plane A hn hAo fun i => ?_
      exact (hA _).trans ((hd y hy _).trans ((hLb i).trans (hbI _)))
    rw [hsign, one_smul, h (g y) (e.1.map_target hy)]
    have h0 : coordinateDifferential (X := S.carrier) e.1 (g y)
        (mfderiv (𝓡 2) (𝓡 2) g y (b (Fin.cast hn.symm 0))) = 1 :=
      (hd y hy _).trans ((hLb _).trans (by simp))
    have h1 : coordinateDifferential (X := S.carrier) e.1 (g y)
        (mfderiv (𝓡 2) (𝓡 2) g y (b (Fin.cast hn.symm 1))) = Complex.I :=
      (hd y hy _).trans ((hLb _).trans (by simp))
    rw [h0, h1, show e.1 (g y) = L y from e.1.right_inv hy]
    simp
  · refine (measure_mono_null (fun z hz => ?_) measure_empty)
    exact (hz.2.2 ⟨L.symm (e.1 _), by simpa [U] using e.1.map_source (hsupp _ hz.2.1),
      (congrArg e.1.symm (L.apply_symm_apply _)).trans (e.1.left_inv (hsupp _ hz.2.1))⟩).elim

/-- **The integral of a two-form is that of its density.** -/
theorem integral_eq_integralForm (C : ComplexStructure S)
    {α : (x : S.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : ContinuousInCharts (𝓡 2) α) {D : atlas ℂ C.Curve → ℂ → ℂ} (hD : IsDensity D)
    (h : ∀ e : atlas ℂ C.Curve, ∀ x : S.carrier, x ∈ e.1.source → ∀ v : Fin 2 → TangentSpace (𝓡 2) x,
      α x v = (D e (e.1 x)).re * (conj (coordinateDifferential (X := S.carrier) e.1 x (v 0)) *
        coordinateDifferential (X := S.carrier) e.1 x (v 1)).im) :
    Manifold.integral (𝓡 2) S.orientation α = (integralForm D).re := by
  obtain ⟨P, hP⟩ : ∃ P : Cutoffs C.Curve, ∀ E, integralForm E = P.integral E := ⟨_, fun _ => rfl⟩
  let ρ : Fin P.num → S.carrier → ℝ := fun j x => (P.fn j x).re
  have hρc : ∀ j, Continuous (ρ j) := fun j => Complex.continuous_re.comp (P.smooth j).continuous
  have hcont : ∀ j, ContinuousInCharts (𝓡 2) fun x => ρ j x • α x := fun j c v =>
    (hρc j).continuousOn.smul (hα c v)
  have hsplit : α = fun x => ∑ j, ρ j x • α x := funext fun x => by
    simp only [ρ, ← Finset.sum_smul, ← Complex.re_sum]
    erw [P.sum_eq_one x, Complex.one_re, one_smul]
  have hadd : ∀ s : Finset (Fin P.num),
      ContinuousInCharts (𝓡 2) (fun x => ∑ j ∈ s, ρ j x • α x) ∧
      Manifold.integral (𝓡 2) S.orientation (fun x => ∑ j ∈ s, ρ j x • α x) =
        ∑ j ∈ s, Manifold.integral (𝓡 2) S.orientation fun x => ρ j x • α x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨fun c v => continuousOn_const (c := (0 : ℝ)), ?_⟩
      rw [Manifold.integral, dif_pos finrank_euclideanSpace_fin.symm]
      refine finsum_eq_zero_of_forall_eq_zero fun c => (integral_congr_ae
        (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
      exact smul_zero _
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ⟨ContinuousInCharts.add (𝓡 2) (hcont j) ih.1, (integral_add_of_continuousInCharts (𝓡 2) S.orientation (hcont j)
        ih.1 finrank_euclideanSpace_fin.symm).trans (congrArg _ ih.2)⟩
  rw [hsplit, (hadd Finset.univ).2, hP, Cutoffs.integral, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hint := integrableOn_mul_density hD (P.smooth j).continuous (P.chart j) (P.tsupport_subset j)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  refine integral_eq_setIntegral_chart C (P.chart j) (hcont j)
    (fun x hx => P.tsupport_subset j (subset_tsupport _ fun h0 => hx ?_)) fun x hx v => ?_
  · simp [ρ, h0]
  · obtain ⟨t, -, ht⟩ := P.nonneg j x
    rw [ContinuousAlternatingMap.smul_apply, h _ x hx v]
    simp [ρ, (P.chart j).1.left_inv hx, ht, mul_assoc]

end FarTopology.ConformalBlocks

end
