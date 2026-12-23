/-
Canonical neighbourhoods: necks and components of positive curvature.
-/
import Canon.Lemmas.Links3.RicciFlow.IndexNotation
import Canon.Lemmas.Links3.RicciFlow.Neck
import Canon.Lemmas.Riemannian.HamiltonIvey.Comparison
import Canon.Lemmas.Riemannian.Surgery.Existence.CanonicalNeighbourhood
import Canon.Published3.RicciFlow.CanonicalNeighbourhood

/-!
# Necks and components of positive curvature

The arguments about Ricci flow count the length of a neck in radii of its sphere, and of a component
of positive curvature they use less than `Published3.RicciFlow.IsPositiveComponentPoint` asks: its
Ricci curvature is positive, and its scalar curvatures and its size are bounded at the scale of its
curvature. They do not use that it is a sphere or a projective space.

* `Published3.RicciFlow.isNeckCentre_of_surgery`, `Published3.RicciFlow.IsNeckCentre.surgery`: the
  centres of necks of the arguments are those of `Published3.RicciFlow.IsNeckCentre`, up to a factor
  of the quality.
* `Published3.RicciFlow.IsPositiveComponentPoint.surgery`: a `C`-component is a component of
  positive curvature of the arguments.
-/

open scoped Manifold ContDiff ENNReal
open Bundle Set Riemannian.Coord

namespace Published3.RicciFlow

section Coordinates

open _root_.Riemannian (IsMetricOn sectionalCurvature ricci)

variable {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {y : Space 3} {k : ℝ}

/-- A pair of vectors of a basis is independent. -/
private theorem linearIndependent_pair (b : Module.Basis (Fin 3) ℝ (Space 3)) {i j : Fin 3}
    (hij : i ≠ j) : LinearIndependent ℝ ![b i, b j] := by
  have := b.linearIndependent.comp ![i, j] fun a c h => by
    fin_cases a <;> fin_cases c <;> simp_all
  rwa [show b ∘ ![i, j] = ![b i, b j] by funext a; fin_cases a <;> rfl] at this

/-- A lower bound for the sectional curvatures gives one for the Ricci tensor and one for the scalar
curvature. -/
theorem lt_ricci_of_lt_sectionalCurvature (hg : IsMetricOn g U) (hy : y ∈ U)
    (h : ∀ u v, LinearIndependent ℝ ![u, v] → k < sectionalCurvature g y u v) {v : Space 3}
    (hv : v ≠ 0) : 2 * k * g y v v < ricci g y v v ∧ 6 * k < scal g y := by
  obtain ⟨b, rfl, hb⟩ := _root_.Riemannian.HamiltonIvey.exists_orthogonal_basis_last hg hy hv
  have h1 := _root_.Riemannian.HamiltonIvey.scal_eq_two_mul_sum hg hy b hb
  have h2 := (_root_.Riemannian.HamiltonIvey.defect_eq_ricci hg hy (b 2)).symm.trans
    (_root_.Riemannian.HamiltonIvey.defect_eq hg hy b hb)
  have h01 := h _ _ (linearIndependent_pair b (i := 0) (j := 1) (by decide))
  have h02 := h _ _ (linearIndependent_pair b (i := 0) (j := 2) (by decide))
  have h12 := h _ _ (linearIndependent_pair b (i := 1) (j := 2) (by decide))
  refine ⟨(lt_div_iff₀ (hg.pos y hy _ hv)).1 ?_, by linarith⟩
  rw [mul_div_assoc] at h2
  linarith

end Coordinates

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {s : Set M} {ε C k : ℝ} {x z : M}

/-- The centres of necks of the arguments are those of `Published3.RicciFlow.IsNeckCentre`. -/
theorem isNeckCentre_of_surgery (h : _root_.Riemannian.Surgery.IsNeckCentre g ε x) :
    IsNeckCentre g ε x :=
  let ⟨Q, φ, hφ, hy⟩ := h
  ⟨Q, φ, isNeck_of_surgery hφ, hy⟩

/-- A centre of an `ε`-neck is one of a `√2 ε`-neck of the arguments. -/
theorem IsNeckCentre.surgery (h : IsNeckCentre g ε x) :
    _root_.Riemannian.Surgery.IsNeckCentre g (√2 * ε) x :=
  let ⟨Q, φ, hφ, hy⟩ := h
  ⟨Q, φ, hφ.surgery, hy⟩

/-- Two points at a small distance in an open subset are close in the manifold. -/
theorem mem_ball_of_distanceIn_lt {r : ℝ} (h : Riemannian.distanceIn g s x z < ENNReal.ofReal r) :
    z ∈ _root_.Riemannian.ball g x r := by
  let : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  refine lt_of_le_of_lt (le_iInf fun γ => le_iInf fun h => le_iInf fun _ => le_iInf fun hγ => ?_) h
  exact Manifold.riemannianEDist_le_pathELength hγ h.1 h.2 zero_le_one

/-- A lower bound for the sectional curvatures gives one for the scalar curvature. -/
theorem lt_scalarCurvatureAt (h : Riemannian.SectionalCurvatureIn g s (Ioi k)) (hz : z ∈ s) :
    6 * k < Riemannian.scalarCurvatureAt g z := by
  rw [← scal_eq_scalarCurvatureAt]
  exact (lt_ricci_of_lt_sectionalCurvature
    (_root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas (Space 3) z))
    ((chartAt (Space 3) z).map_source (mem_chart_source _ z)) (h z hz) (v := vec 0)
    (by simp [vec])).2

/-- Positive sectional curvature gives positive Ricci curvature. -/
theorem ricciTensor_pos (h : Riemannian.SectionalCurvatureIn g s (Ioi 0)) (hz : z ∈ s)
    {v : TangentSpace (𝓡 3) z} (hv : v ≠ 0) : 0 < _root_.Riemannian.ricciTensor g z v v := by
  have := (lt_ricci_of_lt_sectionalCurvature
    (_root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas (Space 3) z))
    ((chartAt (Space 3) z).map_source (mem_chart_source _ z)) (h z hz) hv).1
  rwa [mul_zero, zero_mul] at this

/-- **A `C`-component is a component of positive curvature of the arguments**, with the same
constant. -/
theorem IsPositiveComponentPoint.surgery (h : IsPositiveComponentPoint g C x) :
    _root_.Riemannian.Surgery.IsPositiveComponentPoint g C x := by
  have hx : x ∈ component x := mem_connectedComponent
  have hR {y} (hy : y ∈ component x) : 0 < Riemannian.scalarCurvatureAt g y := by
    simpa using lt_scalarCurvatureAt h.curvature_pos hy
  have hC : 0 < C := by
    have := ENNReal.ofReal_pos.1 (bot_le.trans_lt (h.diameter_lt.trans_le (iInf₂_le x hx)))
    exact (div_pos_iff_of_pos_right (Real.sqrt_pos.2 (hR hx))).1 this
  have hK : IsCompact (component x : Set M) := isCompact_iff_compactSpace.2 <| h.diffeomorphic.elim
    (fun ⟨Φ⟩ => Φ.toHomeomorph.symm.compactSpace) fun ⟨Φ⟩ => Φ.toHomeomorph.symm.compactSpace
  have hc : Continuous (Riemannian.scalarCurvatureAt g) :=
    funext (scal_eq_scalarCurvatureAt g) ▸ (_root_.Riemannian.Global.contMDiff_scal g).continuous
  have hle {y z} (hy : y ∈ component x) (hz : z ∈ component x) :
      Riemannian.scalarCurvatureAt g y ≤ C * Riemannian.scalarCurvatureAt g z := by
    have h1 := lt_scalarCurvatureAt h.lt_curvature hz
    have h2 := le_csSup (hK.bddAbove_image hc.continuousOn) (mem_image_of_mem _ hy)
    have h3 := mul_pos (inv_pos.2 hC) ((hR hy).trans_le h2)
    exact h2.trans ((inv_mul_le_iff₀ hC).1 (by linarith))
  intro z hz
  rw [scal_eq_scalarCurvatureAt, scal_eq_scalarCurvatureAt]
  refine ⟨fun v hv => ricciTensor_pos h.curvature_pos hz hv, hle hx hz, hle hz hx, ?_⟩
  exact mem_ball_of_distanceIn_lt (s := component x) (lt_of_le_of_lt
    (le_iSup₂_of_le x hx
      (le_iSup₂_of_le (f := fun y _ => Riemannian.distanceIn g _ x y) z hz le_rfl))
    (h.diameter_lt.trans_le (iInf₂_le x hx)))

end Manifold

end Published3.RicciFlow
