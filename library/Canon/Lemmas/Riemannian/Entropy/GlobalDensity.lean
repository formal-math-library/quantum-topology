/-
Perelman's function of a density on a manifold.
-/
import Canon.Lemmas.Riemannian.Coordinate.TimeFamily
import Canon.Lemmas.Riemannian.Entropy.CoordinateIdentity
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Riemannian.RicciFlow

/-!
# Perelman's function on a manifold

* `Riemannian.Global.entropyV g τ u`: the entropy integrand less `2τ Δu`; it has the same
  integral as the integrand and obeys the pointwise identity.
* its formula in any chart of the atlas, its smoothness, also jointly in time and space along a
  Ricci flow.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian.Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {x : M} {u : M → ℝ} {τ : ℝ}

/-- Perelman's function `v`: the entropy integrand less `2τ Δu`. -/
noncomputable def entropyV (τ : ℝ) (u : M → ℝ) (x : M) : ℝ :=
  entropyDensity g τ u x - 2 * τ * lap g u x

/-- The entropy integrand in the coordinates of any chart of the atlas. -/
theorem entropyDensity_eq (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source)
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) :
    entropyDensity g τ u x = Entropy.densityW (chartMetric g.inner e) τ (u ∘ e.symm) (e x) := by
  have h1 := (hu x).of_le (WithTop.coe_le_coe.2 le_top : (1 : ℕ∞ω) ≤ ∞)
  rw [entropyDensity, scal_eq g he hx, gradInner_eq g he hx h1 h1, Entropy.densityW,
    Entropy.logScale, Function.comp_apply, e.left_inv hx]

/-- Perelman's function in the coordinates of any chart of the atlas. -/
theorem entropyV_eq (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source)
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) :
    entropyV g τ u x = Entropy.densityV (chartMetric g.inner e) τ (u ∘ e.symm) (e x) := by
  rw [entropyV, Entropy.densityV, entropyDensity_eq g he hx hu,
    lap_eq g he hx ((hu x).of_le (WithTop.coe_le_coe.2 le_top))]

/-- Perelman's function read in a chart is that of the chart's coordinates. -/
theorem entropyV_comp_symm (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ e.target) :
    entropyV g τ u (e.symm y) = Entropy.densityV (chartMetric g.inner e) τ (u ∘ e.symm) y := by
  rw [entropyV_eq g he (e.map_target hy) hu, e.right_inv hy]

/-- The entropy integrand of a smooth positive density is smooth. -/
theorem contMDiff_entropyDensity (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (entropyDensity g τ u) :=
  contMDiff_of_chart (fun e => Entropy.densityW (chartMetric g.inner e) τ (u ∘ e.symm))
    (fun e he => by
      have hm := isMetricOn_chartMetric g he
      have h := contDiffOn_comp_symm he hu
      exact ((contDiffOn_const.mul (((Coord.contDiffOn_gradInner hm h h).div h
        fun z _ => (hpos (e.symm z)).ne').add ((Coord.contDiffOn_scal hm).mul h))).sub
        (h.mul (h.log fun z _ => (hpos (e.symm z)).ne'))).sub (contDiffOn_const.mul h))
    fun _ he _ hx => entropyDensity_eq g he hx hu

/-- Perelman's function of a smooth positive density is smooth. -/
theorem contMDiff_entropyV (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (entropyV g τ u) :=
  contMDiff_of_chart
    (fun e y => entropyDensity g τ u (e.symm y) - 2 * τ * lap g u (e.symm y))
    (fun _ he => (contDiffOn_comp_symm he (contMDiff_entropyDensity g hu hpos)).sub
      (contDiffOn_const.mul (contDiffOn_comp_symm he (contMDiff_lap g hu))))
    fun e _ x hx => by rw [entropyV, e.left_inv hx]

/-- Near the point, Perelman's function read in the preferred chart is that of its coordinates. -/
theorem lap_entropyV (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) :
    lap g (entropyV g τ u) x = Coord.lap (chartG g x)
      (Entropy.densityV (chartG g x) τ (u ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm))
      (chartPt x) :=
  Entropy.lap_congr (((chartAt (EuclideanSpace ℝ (Fin n)) x).open_target.eventually_mem
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x))).mono fun _ hz =>
      entropyV_comp_symm g (chart_mem_atlas _ x) hu hz)

variable {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} {w : ℝ → M → ℝ}

/-- A function that is smooth in time and space in every chart is smooth at each time. -/
theorem contMDiff_of_jointly (hw : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => w p.1 (e.symm p.2)) (I ×ˢ e.target))
    {t : ℝ} (ht : t ∈ I) : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w t) :=
  contMDiff_of_chart (fun e => w t ∘ e.symm)
    (fun e he => Coord.contDiffOn_slice (F := fun s z => w s (e.symm z)) (hw e he) ht)
    fun e _ x hx => by simp [e.left_inv hx]

/-- Along a Ricci flow Perelman's function is smooth in time and space in every chart. -/
theorem contDiffOn_entropyV_time (hG : IsRicciFlowOn G I)
    (hw : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
      ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => w p.1 (e.symm p.2)) (I ×ˢ e.target))
    (hpos : ∀ t ∈ I, ∀ x, 0 < w t x) {a : ℝ} (ha : ∀ t ∈ I, t < a)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      entropyV (G p.1) (a - p.1) (w p.1) (e.symm p.2)) (I ×ˢ e.target) := by
  have hF : Coord.IsMetricFamilyOn (fun s => chartMetric (G s).inner e) I e.target :=
    ⟨hG.ordConnected, hG.nontrivial, fun s _ => isMetricOn_chartMetric (G s) he,
      hG.contDiffOn_chartMetric e he⟩
  set F : ℝ → Coord.Space n → ℝ := fun s z => w s (e.symm z)
  have h : ContDiffOn ℝ ∞ (fun p : ℝ × Coord.Space n => F p.1 p.2) (I ×ˢ e.target) := hw e he
  have hne : ∀ p ∈ I ×ˢ e.target, F p.1 p.2 ≠ 0 := fun p hp => (hpos p.1 hp.1 _).ne'
  have hτ : ContDiffOn ℝ ∞ (fun p : ℝ × Coord.Space n => a - p.1) (I ×ˢ e.target) :=
    contDiffOn_const.sub contDiffOn_fst
  have hlog : ContDiffOn ℝ ∞ (fun p : ℝ × Coord.Space n => Entropy.logScale n (a - p.1))
      (I ×ˢ e.target) :=
    contDiffOn_const.mul ((contDiffOn_const.mul hτ).log fun p hp =>
      (mul_pos (by positivity) (sub_pos.2 (ha p.1 hp.1))).ne')
  refine ((((hτ.mul (((hF.contDiffOn_gradInner h h).div h hne).add
    (hF.contDiffOn_scal.mul h))).sub (h.mul (h.log hne))).sub
    ((hlog.add (contDiffOn_const (c := (n : ℝ)))).mul h)).sub
    (((contDiffOn_const (c := (2 : ℝ))).mul hτ).mul (hF.contDiffOn_lap h))).congr fun p hp => ?_
  exact entropyV_comp_symm (G p.1) he (contMDiff_of_jointly hw hp.1) hp.2

end Riemannian.Global
