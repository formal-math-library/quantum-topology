import Canon.Topology.ManifoldGraph.Basic
import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section

namespace TangentManifoldOrientation

open Set Topology Bundle
open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- The determinant of `n` vectors against a fixed basis depends continuously on the vectors. -/
theorem continuous_basis_det {n : ℕ} (c : Module.Basis (Fin n) ℝ E) :
    Continuous fun w : Fin n → E => c.det w := by
  have h : (fun w : Fin n → E => c.det w) = fun w => (c.toMatrix w).det := by
    funext w
    exact c.det_apply w
  rw [h]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  simp only [Module.Basis.toMatrix_apply]
  exact ((c.coord i).continuous_of_finiteDimensional).comp (continuous_apply j)

omit [FiniteDimensional ℝ E] in
/-- Change of reference basis for determinants: `det_b w = det_b c · det_c w`. -/
theorem det_factor {n : ℕ} (b c : Module.Basis (Fin n) ℝ E) (w : Fin n → E) :
    b.det w = b.det c * c.det w := by
  conv_lhs => rw [AlternatingMap.eq_smul_basis_det c b.det]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The sign argument: if `L` carries the frame `cy` to vectors positive against the frame `cx`,
and the bases `b`, `b'` agree with `cx`, `cy` alike (both or neither), then `L` carries `b'` to
vectors positive against `b`. -/
theorem det_pos_of_frames {n : ℕ} (b b' cx cy : Module.Basis (Fin n) ℝ E) (L : E →ₗ[ℝ] E)
    {s : Prop} (hx : cx.orientation = b.orientation ↔ s)
    (hy : cy.orientation = b'.orientation ↔ s) (hpos : 0 < cx.det fun i => L (cy i)) :
    0 < b.det fun i => L (b' i) := by
  have h2 : b.det (fun i => L (b' i)) = b.det (fun i => L (cy i)) * cy.det b' := by
    have e := congrArg (fun f : E [⋀^Fin n]→ₗ[ℝ] ℝ => f b')
      (AlternatingMap.eq_smul_basis_det cy (b.det.compLinearMap L))
    simpa using e
  rw [h2, det_factor b cx]
  have hbx := Module.Basis.orientation_eq_iff_det_pos b cx
  have hyb := Module.Basis.orientation_eq_iff_det_pos cy b'
  have nx := (b.isUnit_det cx).ne_zero
  have ny := (cy.isUnit_det b').ne_zero
  by_cases hs : s
  · have ax : 0 < b.det cx := hbx.1 (hx.2 hs).symm
    have ay : 0 < cy.det b' := hyb.1 (hy.2 hs)
    exact mul_pos (mul_pos ax hpos) ay
  · have ax : b.det cx < 0 :=
      lt_of_le_of_ne (not_lt.1 fun hp => hs (hx.1 (hbx.2 hp).symm)) nx
    have ay : cy.det b' < 0 := lt_of_le_of_ne (not_lt.1 fun hp => hs (hy.1 (hyb.2 hp))) ny
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ax hpos) ay

omit [FiniteDimensional ℝ E] in
/-- In the trivialization of the tangent bundle at `x`, a tangent vector at a point `y` of the
chart domain at `x` goes to its image under the derivative at `y` of the extended chart at
`x`. -/
theorem trivializationAt_snd {x y : M} (p : TangentBundle I M) (hp : p.proj = y)
    (hy : y ∈ (chartAt H x).source) :
    (trivializationAt E (TangentSpace I) x p).2 = mfderiv I 𝓘(ℝ, E) (extChartAt I x) y p.2 := by
  subst hp
  refine Eq.trans ?_
    (DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_trivializationAt hy) p.2)
  exact (Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt E (TangentSpace I) x) (by simpa using hy) p.2).symm

/-- A tangent orientation of a `C¹` manifold, of the dimension of the model, read as an
orientation of the manifold in the sense of charts: the same orientation at every point; near each
point `x`, the derivative of the extended chart at `x` carries bases positive at nearby points to
bases positive at `x`. -/
def toManifoldOrientation (o : TangentOrientation I M (Module.finrank ℝ E)) :
    ManifoldOrientation I M where
  toFun := o.toFun
  eventually_det_pos x := by
    obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame x
    obtain ⟨cx, hcx, hsx⟩ := h x (mem_of_mem_nhds hU)
    have hS : (chartAt H x).source ∈ 𝓝 x :=
      (chartAt H x).open_source.mem_nhds (mem_chart_source H x)
    have hV : U ∩ (chartAt H x).source ∈ 𝓝 x := Filter.inter_mem hU hS
    have hG : ContinuousAt
        (fun y => fun i => (trivializationAt E (TangentSpace I) x (v i y)).2) x := by
      refine continuousAt_pi.2 fun i => ContinuousOn.continuousAt ?_ hV
      refine continuous_snd.comp_continuousOn
        ((trivializationAt E (TangentSpace I) x).continuousOn.comp
          ((hv i).mono inter_subset_left) ?_)
      intro y hy
      obtain ⟨b, hb, -⟩ := h y hy.1
      rw [Trivialization.mem_source, (hb i).1]
      simpa using hy.2
    have hGx : (fun i => (trivializationAt E (TangentSpace I) x (v i x)).2) = ⇑cx := by
      funext i
      rw [trivializationAt_snd (v i x) (hcx i).1 (mem_chart_source H x),
        mfderiv_extChartAt_self, (hcx i).2]
      rfl
    have hpos : ∀ᶠ y in 𝓝 x,
        0 < cx.det (fun i => (trivializationAt E (TangentSpace I) x (v i y)).2) := by
      have hc := (continuous_basis_det (E := E) cx).continuousAt.comp hG
      have h1 : (0 : ℝ) < cx.det (fun i => (trivializationAt E (TangentSpace I) x (v i x)).2) := by
        rw [hGx, cx.det_self]
        exact one_pos
      exact continuousAt_const.eventually_lt hc h1
    filter_upwards [hpos, hU, hS] with y hy hyU hyS
    intro b b' hb hb'
    obtain ⟨cy, hcy, hsy⟩ := h y hyU
    let L0 : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I x) y
    let L : E →ₗ[ℝ] E := L0
    have hLc : (fun i => (trivializationAt E (TangentSpace I) x (v i y)).2) =
        fun i => L (cy i) := by
      funext i
      rw [trivializationAt_snd (v i y) (hcy i).1 hyS, (hcy i).2]
      rfl
    rw [hLc] at hy
    exact det_pos_of_frames (E := E) b b' cx cy L (s := s = true)
      ⟨fun h => hsx.1 (h.trans hb), fun h => (hsx.2 h).trans hb.symm⟩
      ⟨fun h => hsy.1 (h.trans hb'), fun h => (hsy.2 h).trans hb'.symm⟩ hy

/-- Every tangent orientation of a `C¹` manifold of the dimension `m` of the model is, reindexed
to `Fin (finrank ℝ E)`, the orientation of a manifold orientation in the sense of charts. -/
theorem exists_manifoldOrientation {m : ℕ} (o : TangentOrientation I M m)
    (hm : Module.finrank ℝ E = m) :
    ∃ o' : ManifoldOrientation I M,
      ∀ x, Orientation.reindex ℝ E (finCongr hm) (o'.toFun x) = o.toFun x := by
  subst hm
  refine ⟨toManifoldOrientation o, fun x => ?_⟩
  simp [toManifoldOrientation, Orientation.reindex_refl]
  rfl

end TangentManifoldOrientation
