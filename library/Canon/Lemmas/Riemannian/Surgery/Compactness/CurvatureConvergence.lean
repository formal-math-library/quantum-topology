/-
Curvature quantities along smoothly converging metrics in coordinates.
-/
import Canon.Lemmas.Gauge.Patching.LimitCocycle
import Canon.Lemmas.Riemannian.Coordinate.TensorConvergence
import Canon.Lemmas.Riemannian.Geometrisation.CurvatureLimit

/-!
# Curvature along converging metrics

Along metrics that converge with all derivatives near a point the Ricci components converge with
all derivatives, so `|∇R|²`, `ΔR` and `|Ric|²` converge at the point.

* `Riemannian.Coord.tendstoNear_ric`.
* `Riemannian.Coord.tendsto_gradInner`, `tendsto_lap`, `tendsto_tensorInner`.
-/

open Filter Set
open scoped ContDiff Topology
open SmoothConvergence (TendstoNear)

set_option maxSynthPendingDepth 5

namespace Riemannian.Coord

variable {n : ℕ} {ι : Type*} {l : Filter ι} {G : ι → Space n → Form n} {g : Space n → Form n}
  {U : Set (Space n)} {y : Space n}

/-- The components of the Ricci tensor of a metric, through its two-jet. -/
theorem ric_eq_ricOfJet (hg : IsMetricOn g U) (hy : y ∈ U) (j k : Fin n) :
    ric g j k y =
      ricOfJet ((g y, fderiv ℝ g y), fderiv ℝ (fderiv ℝ g) y) (vec j) (vec k) := by
  rw [ricOfJet_eq hg hy, tensorMap_apply]
  simp [vec, PiLp.single_apply]
  rfl

/-- The Ricci components converge with all derivatives. -/
theorem tendstoNear_ric (hG : ∀ᶠ m in l, IsMetricOn (G m) U) (hg : IsMetricOn g U) (hy : y ∈ U)
    (h : TendstoNear l G g y) (j k : Fin n) :
    TendstoNear l (fun m => ric (G m) j k) (ric g j k) y := by
  have : FiniteDimensional ℝ (Form n) := inferInstance
  have happly : ContDiff ℝ ∞ fun A : Form n => A (vec j) (vec k) :=
    (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const
  refine ((tendstoNear_ricOfJet h (det_gram_pos hg hy).ne').comp isOpen_univ happly.contDiffOn
    (mem_univ _)).congr (hg.isOpen.mem_nhds hy) ?_ (fun z hz => ric_eq_ricOfJet hg hz j k)
  exact hG.mono fun m hm z hz => ric_eq_ricOfJet hm hz j k

variable {f e : ι → Space n → ℝ} {f₀ e₀ : Space n → ℝ}

/-- The inner products of differentials converge. -/
theorem tendsto_gradInner (hg : IsMetricOn g U) (hy : y ∈ U) (h : TendstoNear l G g y)
    (hf : TendstoNear l f f₀ y) (he : TendstoNear l e e₀ y) :
    Tendsto (fun m => gradInner (G m) (f m) (e m) y) l (𝓝 (gradInner g f₀ e₀ y)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (tendstoNear_ginv h hg hy i j).tendsto_apply.mul
      ((tendsto_clm_apply hf.fderiv.tendsto_apply tendsto_const_nhds).mul
        (tendsto_clm_apply he.fderiv.tendsto_apply tendsto_const_nhds))

/-- The Laplacians converge. -/
theorem tendsto_lap (hG : ∀ᶠ m in l, IsMetricOn (G m) U) (hg : IsMetricOn g U) (hy : y ∈ U)
    (h : TendstoNear l G g y) (hf : TendstoNear l f f₀ y) :
    Tendsto (fun m => lap (G m) (f m) y) l (𝓝 (lap g f₀ y)) := by
  have hγ : ∀ k i j, Tendsto (fun m => gamma (G m) k i j y) l (𝓝 (gamma g k i j y)) :=
    fun k i j => (tendstoNear_gamma h hG hg hy k i j).tendsto_apply
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (tendstoNear_ginv h hg hy i j).tendsto_apply.mul
      ((tendstoNear_pd i (tendstoNear_pd j hf)).tendsto_apply.sub
        (tendsto_finsetSum _ fun k _ => (hγ k i j).mul (tendstoNear_pd k hf).tendsto_apply))

/-- The inner products of converging tensors converge. -/
theorem tendsto_tensorInner (hg : IsMetricOn g U) (hy : y ∈ U) (h : TendstoNear l G g y)
    {S T : ι → Fin n → Fin n → Space n → ℝ} {S₀ T₀ : Fin n → Fin n → Space n → ℝ}
    (hS : ∀ i j, Tendsto (fun m => S m i j y) l (𝓝 (S₀ i j y)))
    (hT : ∀ i j, Tendsto (fun m => T m i j y) l (𝓝 (T₀ i j y))) :
    Tendsto (fun m => tensorInner (G m) (S m) (T m) y) l (𝓝 (tensorInner g S₀ T₀ y)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
    tendsto_finsetSum _ fun m _ =>
      ((tendstoNear_ginv h hg hy i k).tendsto_apply.mul
        (tendstoNear_ginv h hg hy j m).tendsto_apply).mul ((hS i j).mul (hT k m))

end Riemannian.Coord
