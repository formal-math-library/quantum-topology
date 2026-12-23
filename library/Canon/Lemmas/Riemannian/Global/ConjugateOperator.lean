/-
The conjugate heat operator of a Ricci flow, run backwards in time.
-/
import Canon.Lemmas.Parabolic.Manifold.Existence
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.PositiveRicci.Setting

/-!
# The conjugate heat operator of a Ricci flow

Along a Ricci flow `G` the conjugate heat equation `∂u/∂t = -Δu + R u` becomes, in the reversed
time `s = t₀ - t`, the parabolic equation `∂u/∂s = Δu - R u`.

* `Riemannian.Global.conjugateOp G t₀`: the operators `u ↦ Δu - R u` of the metrics `G (t₀ - s)`.
* `Riemannian.Global.isEllipticFamily_conjugateOp`: they form an elliptic family on `[0, t₀]`.
* `Riemannian.Global.hasDerivWithinAt_reversed`, `contDiffOn_reversed`: a solution of this
  family, reversed in time, solves the conjugate heat equation and is smooth.
-/

open scoped Manifold ContDiff Topology
open Bundle Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The Laplacian of a smooth function by its first two derivatives. -/
theorem lap_eq_coordOp (hU : IsOpen U) {f : Space n → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U)
    (c : ℝ) :
    lap g f y + c * f y = Parabolic.coordOp (fun i j => ginv g i j y)
      (fun k => -∑ i, ∑ j, ginv g i j y * gamma g k i j y) c f y := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((hf.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp)
  have h2 : ∀ i j, pd i (pd j f) y = fderiv ℝ (fderiv ℝ f) y (vec i) (vec j) := fun i j => by
    show fderiv ℝ (fun z => fderiv ℝ f z (vec j)) y (vec i) = _
    rw [((hd.hasFDerivAt.clm_apply (hasFDerivAt_const (vec j) y))).fderiv]
    simp
  have e : ∑ k, (∑ i, ∑ j, ginv g i j y * gamma g k i j y) * pd k f y =
      ∑ i, ∑ j, ∑ k, ginv g i j y * (gamma g k i j y * pd k f y) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  simp only [lap, hess, cov1, h2, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib,
    Parabolic.coordOp]
  rw [sub_eq_add_neg, ← e, ← Finset.sum_neg_distrib]
  simp only [← neg_mul]
  rfl

end Coord

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The operator `u ↦ Δu - R u` of the metric `G (t₀ - s)`: the conjugate heat operator in the
reversed time `s`. -/
noncomputable def conjugateOp (t₀ s : ℝ) (u : M → ℝ) (x : M) : ℝ :=
  lap (G (t₀ - s)) u x - scal (G (t₀ - s)) x * u x

variable {G} {t₀ : ℝ}

/-- **The conjugate heat operator, backwards in time, is an elliptic family.** -/
theorem isEllipticFamily_conjugateOp {I : Set ℝ} (hG : IsRicciFlowOn G I)
    (hsub : Icc 0 t₀ ⊆ I) :
    Parabolic.IsEllipticFamily n t₀ (conjugateOp G t₀) := by
  refine ⟨fun x => ?_⟩
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  have hF := hG.isMetricFamilyOn_chart he
  have hmaps : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin n) => (t₀ - p.1, p.2))
      (Icc 0 t₀ ×ˢ e.target) (I ×ˢ e.target) := fun p hp =>
    ⟨hsub ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  have hrev : ∀ {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ},
      ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1 p.2) (I ×ˢ e.target) →
      ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F (t₀ - p.1) p.2)
        (Icc 0 t₀ ×ˢ e.target) := fun hF =>
    hF.comp ((contDiffOn_const.sub contDiffOn_fst).prodMk contDiffOn_snd) hmaps
  refine ⟨fun i j p => Coord.ginv (chartMetric (G (t₀ - p.1)).inner e) i j p.2,
    fun k p => -∑ i, ∑ j, Coord.ginv (chartMetric (G (t₀ - p.1)).inner e) i j p.2 *
      Coord.gamma (chartMetric (G (t₀ - p.1)).inner e) k i j p.2,
    fun p => -Coord.scal (chartMetric (G (t₀ - p.1)).inner e) p.2,
    fun i j => hrev (F := fun s y => Coord.ginv (chartMetric (G s).inner e) i j y)
      (hF.contDiffOn_ginv i j),
    fun k => (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hrev (F := fun s y => Coord.ginv (chartMetric (G s).inner e) i j y)
        (hF.contDiffOn_ginv i j)).mul
      (hrev (F := fun s y => Coord.gamma (chartMetric (G s).inner e) k i j y)
        (hF.contDiffOn_gamma k i j))).neg,
    (hrev (F := fun s y => Coord.scal (chartMetric (G s).inner e) y) hF.contDiffOn_scal).neg,
    fun s hs y hy => ?_⟩
  have hm := isMetricOn_chartMetric (G (t₀ - s)) he
  refine ⟨fun i j => Coord.ginv_symm hm y i j, fun ξ hξ => ?_, fun u hu => ?_⟩
  · have hp := (Matrix.posDef_iff_dotProduct_mulVec.1 (Coord.posDef_gram hm hy).inv).2 hξ
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at hp
    refine lt_of_lt_of_eq hp (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    simp only [Coord.ginv]
    ring
  · have hx : e.symm y ∈ e.source := e.map_target hy
    rw [conjugateOp, sub_eq_add_neg, ← neg_mul,
      ← Coord.lap_eq_coordOp e.open_target (contDiffOn_comp_symm he hu) hy,
      lap_eq (G (t₀ - s)) he hx ((hu _).of_le (WithTop.coe_le_coe.2 le_top)),
      scal_eq (G (t₀ - s)) he hx, e.right_inv hy]
    rfl

variable {v : ℝ → M → ℝ}

/-- A solution of the reversed family, reversed again, solves the conjugate heat equation. -/
theorem hasDerivWithinAt_reversed (hv : Parabolic.IsSolutionOnManifold n (conjugateOp G t₀) 0 t₀ v)
    {t : ℝ} (ht : t ∈ Icc 0 t₀) (x : M) :
    HasDerivWithinAt (fun r => v (t₀ - r) x)
      (-lap (G t) (v (t₀ - t)) x + scal (G t) x * v (t₀ - t) x) (Icc 0 t₀) t := by
  have hmem : ∀ r ∈ Icc 0 t₀, t₀ - r ∈ Icc 0 t₀ := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hd : HasDerivWithinAt (fun r : ℝ => t₀ - r) (-1) (Icc 0 t₀) t := by
    simpa using ((hasDerivAt_id t).const_sub t₀).hasDerivWithinAt
  refine ((hv.equation (t₀ - t) (hmem t ht) x).comp t hd hmem).congr_deriv ?_
  rw [conjugateOp, sub_sub_cancel]
  ring

omit [IsManifold (𝓡 n) ∞ M] in
/-- A solution of the reversed family, reversed again, is smooth in time and space. -/
theorem contDiffOn_reversed {L : ℝ → (M → ℝ) → M → ℝ}
    (hv : Parabolic.IsSolutionOnManifold n L 0 t₀ v)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => v (t₀ - p.1) (e.symm p.2))
      (Icc 0 t₀ ×ˢ e.target) :=
  (hv.contDiffOn e he).comp ((contDiffOn_const.sub contDiffOn_fst).prodMk contDiffOn_snd)
    fun _ hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩

end Global

end Riemannian
