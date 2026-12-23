/-
Functions cutting out the edges of an adapted region and a field pointing off the ends.
-/
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.OutwardOfNegative
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Port.Manifold.ThreeSurface.Collar
import Canon.Lemmas.Sutured.Decomposition.Adapted
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.Crossing
import Canon.Lemmas.Sutured.LevelNearBoundary

/-!
# Edge functions and the field at the ends

Over a region in normal position each kind of edge is, near its closure in the manifold, the zero
set on the level of one smooth function that is positive on the rest of the region and negative
outside.  There is one smooth field that is tangent to the level zero, points into the manifold
along the sutures and increases both edge functions near the closures of the edges.

## Main results

* `Sutured.BalancedDiagram.IsAdaptedTo.disjoint_closure_edges`
* `Sutured.BalancedDiagram.IsAdaptedTo.exists_endField`: the functions and the field.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

/-- Some smooth non-negative function vanishes exactly on the boundary and is regular there. -/
theorem exists_regular_boundaryFunction :
    ∃ s : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ s ∧ (∀ x, 0 ≤ s x) ∧
      (∀ x, s x = 0 ↔ x ∈ (𝓡∂ 3).boundary M) ∧
      ∀ x ∈ (𝓡∂ 3).boundary M, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s x ≠ 0 := by
  obtain ⟨τ, hτ, hτ0, hτd⟩ := Port.exists_boundaryFunction (M := M)
  simp only [Port.manifoldBoundary_eq_boundary] at hτ0 hτd
  refine ⟨τ, hτ, fun x => (hτ0 x).1, fun x => (hτ0 x).2, fun x hx h0 => ?_⟩
  obtain ⟨L, hL, hLv⟩ := hτd (chartAt (EuclideanHalfSpace 3) x)
    (IsManifold.chart_mem_maximalAtlas x) x (mem_chart_source _ x) hx
  have hr : range (𝓡∂ 3) = {z : EuclideanSpace ℝ (Fin 3) | 0 ≤ z 0} :=
    range_modelWithCornersEuclideanHalfSpace 3
  have hd : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) τ x L := by
    refine ⟨hτ.continuous.continuousAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, mfld_simps]
    rw [hr]
    refine hL.mono_of_mem_nhdsWithin (inter_mem (nhdsWithin_le_nhds ?_) self_mem_nhdsWithin)
    refine ((chartAt (EuclideanHalfSpace 3) x).open_target.preimage
      (𝓡∂ 3).continuous_symm).mem_nhds ?_
    show (𝓡∂ 3).symm ((𝓡∂ 3) (chartAt (EuclideanHalfSpace 3) x x)) ∈
      (chartAt (EuclideanHalfSpace 3) x).target
    rw [(𝓡∂ 3).left_inv]
    exact (chartAt _ x).map_source (mem_chart_source _ x)
  have hL0 : L = 0 := by rw [hd.mfderiv] at h0; exact h0
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0)
    (hLv (EuclideanSpace.single 0 1) (by simp [hL0]))
  simp [Port.coordProj_self] at h1

namespace BalancedDiagram

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The height increases along the field on the level zero. -/
theorem mfderiv_height_field_pos_of_eq_zero {q : M} (h0 : D.height q = 0) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q (D.field q)) := by
  obtain ⟨-, -, -, hzero, hlz, huz, ⟨-, hm, hp, -⟩, hinc, -⟩ := D.isGradientLike
  refine hinc q (fun ⟨i, z, hq⟩ => ?_) fun hw => ?_
  · rcases hq with rfl | rfl
    · rw [hm _ ((γ.mem_rMinus_iff i (z, -1)).2 le_rfl)] at h0; norm_num at h0
    · rw [hp _ ((γ.mem_rPlus_iff i (z, 1)).2 le_rfl)] at h0; norm_num at h0
  · rcases (hzero q).1 hw with ⟨i, rfl⟩ | ⟨j, rfl⟩
    exacts [(hlz i).2.ne h0, (huz j).2.ne' h0]

/-- On the boundary at level zero the field is tangent to the boundary. -/
theorem mfderiv_field_eq_zero_of_boundary {s : M → ℝ}
    (hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ s) (hsb : ∀ x ∈ (𝓡∂ 3).boundary M, s x = 0) {q : M}
    (hq : q ∈ (𝓡∂ 3).boundary M) (h0 : D.height q = 0) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s q (D.field q)) = 0 := by
  obtain ⟨-, -, -, -, -, -, ⟨-, hm, hp, -⟩, -, hbd⟩ := D.isGradientLike
  have hq' := hq
  rw [γ.boundary_eq, D.tori_eq_empty, union_empty] at hq'
  obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ : ∃ i, q ∈ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} :=
    mem_iUnion.1 (hq'.resolve_left fun h => h.elim (fun h => by simp [hp _ h] at h0)
      fun h => by simp [hm _ h] at h0)
  set c := fun r : ℝ => γ.collar i (z, r)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c t :=
    (((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt
      (by simp)
  obtain ⟨a, -, hav⟩ := (hbd _).2.2 i z t (Ioo_subset_Icc_self ht) rfl
  change (D.field (γ.collar i (z, t)) : EuclideanSpace ℝ (Fin 3)) =
    a • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) at hav
  have h1 := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp t ((hs (c t)).mdifferentiableAt (by simp)) hc)
  have h2 : s ∘ c = fun _ => (0 : ℝ) := funext fun r => hsb _ (γ.collar_subset i ⟨_, rfl⟩)
  rw [h2, mfderiv_const] at h1
  rw [hav]
  refine ((mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s (γ.collar i (z, t))).map_smul a _).trans ?_
  show a • (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s (c t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c t) (1 : ℝ) = (0 : ℝ)
  exact (congrArg (fun y : ℝ => a • y) h1.symm).trans (smul_zero a)

/-- A vector tangent to the level at a point of the surface is tangent to the surface. -/
theorem exists_mfderiv_inclusion_eq {p : D.Surface}
    {v : TangentSpace (𝓡∂ 3) (D.inclusion p)}
    (hv : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (D.inclusion p) v) = 0) :
    ∃ a, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion p a = v := by
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion p
  let F : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (D.inclusion p)
  have hFA : ∀ a, F (A a) = 0 := fun a => by
    have h1 := congrArg (fun L => L a) (mfderiv_comp p
      ((D.isGradientLike.2.1 (D.inclusion p)).mdifferentiableAt (by simp))
      ((D.contMDiff p).mdifferentiableAt (by simp)))
    have h2 : D.height ∘ D.inclusion = fun _ => (0 : ℝ) :=
      funext fun x => (D.range_inclusion.subset ⟨x, rfl⟩).2
    rw [h2, mfderiv_const] at h1
    exact h1.symm
  have hF : F ≠ 0 := fun h => by
    have h1 := D.mfderiv_height_field_pos_of_eq_zero (D.range_inclusion.subset ⟨p, rfl⟩).2
    change 0 < F (D.field (D.inclusion p)) at h1
    rw [h] at h1
    exact lt_irrefl (0 : ℝ) h1
  have hle : LinearMap.range A.toLinearMap ≤ LinearMap.ker F.toLinearMap := by
    rintro _ ⟨a, rfl⟩
    exact hFA a
  have h2 : Module.finrank ℝ (LinearMap.range A.toLinearMap) = 2 :=
    (LinearMap.finrank_range_of_inj (D.injective_mfderiv p)).trans Complex.finrank_real_complex
  have h3 : Module.finrank ℝ (LinearMap.ker F.toLinearMap) ≤ 2 := by
    have hne : LinearMap.ker F.toLinearMap ≠ ⊤ := fun h =>
      hF (ContinuousLinearMap.ext fun x => LinearMap.congr_fun (LinearMap.ker_eq_top.1 h) x)
    have := Submodule.finrank_lt hne
    rw [finrank_euclideanSpace_fin] at this
    omega
  exact (Submodule.eq_of_le_of_finrank_le hle (h3.trans h2.ge)).ge hv

/-- A vector tangent to the level at a point of the surface is the velocity of a curve in the
surface. -/
theorem exists_levelCurve {p : D.Surface} {v : TangentSpace (𝓡∂ 3) (D.inclusion p)}
    (hv : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (D.inclusion p) v) = 0) :
    ∃ σ : ℝ → D.Surface, σ 0 = p ∧ ContinuousAt σ 0 ∧ ∀ φ : M → ℝ,
      MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) φ (D.inclusion p) → HasDerivAt (φ ∘ D.inclusion ∘ σ)
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ (D.inclusion p) v) 0 := by
  obtain ⟨a, ha⟩ := D.exists_mfderiv_inclusion_eq hv
  set ch := chartAt ℂ p
  let a' : ℂ := a
  let line : ℝ → ℂ := fun t => ch p + t • a'
  have hl0 : line 0 = ch p := by simp [line]
  have hps : p ∈ ch.source := mem_chart_source ℂ p
  refine ⟨ch.symm ∘ line, by simp [hl0, ch.left_inv hps], ?_, fun φ hφ => ?_⟩
  · refine ContinuousAt.comp ?_ (by fun_prop : Continuous line).continuousAt
    rw [hl0]
    exact ch.continuousAt_symm (ch.map_source hps)
  · have h := (hφ.comp p ((D.contMDiff p).mdifferentiableAt (by simp))).hasMFDerivAt.2
    rw [mfderiv_comp p hφ ((D.contMDiff p).mdifferentiableAt (by simp))] at h
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, mfld_simps,
      chartAt_self_eq, id_comp] at h
    have h' : HasFDerivAt ((φ ∘ D.inclusion) ∘ ch.symm)
        ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
            mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ (D.inclusion p)).comp
          (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
            mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion p)) (ch p) := hasFDerivWithinAt_univ.1 h
    have h2 : HasDerivAt line a' 0 := by
      simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const a').const_add (ch p)
    rw [← hl0] at h'
    refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) h' h2).congr_deriv ?_
    rw [← ha]
    rfl

/-- A level-tangent vector at a point of level zero extends to a smooth field near the point
that is tangent to the levels. -/
theorem exists_levelField {q : M} (h0 : D.height q = 0) {v : TangentSpace (𝓡∂ 3) q}
    (hv : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q v) = 0) :
    ∃ (U : Set M) (V : ∀ x, TangentSpace (𝓡∂ 3) x), IsOpen U ∧ q ∈ U ∧
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 3) M)) U ∧
      V q = v ∧ ∀ x ∈ U, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x (V x)) = 0 := by
  set e := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡∂ 3)) q
  set y := (e ⟨q, v⟩).2
  let V₀ : ∀ x, TangentSpace (𝓡∂ 3) x := fun x => e.symmL ℝ x y
  have hb : q ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hV₀ : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => (⟨x, V₀ x⟩ : TangentBundle (𝓡∂ 3) M)) e.baseSet := by
    refine (e.contMDiffOn_section_baseSet_iff (IB := 𝓡∂ 3) (n := ∞)).2
      ((contMDiffOn_const (c := y)).congr fun x hx => ?_)
    simp only [V₀, Bundle.Trivialization.symmL_apply _ hx]
    rw [e.apply_mk_symm hx]
  let g : M → ℝ := fun x => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x (D.field x)
  have hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g := fun x =>
    Manifold.contMDiffAt_mfderiv_apply (D.isGradientLike.2.1 x) (D.isGradientLike.1 x)
  let d : M → ℝ := fun x => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x (V₀ x)
  set U := e.baseSet ∩ {x | 0 < g x}
  have hU : IsOpen U := e.open_baseSet.inter (isOpen_lt continuous_const hg.continuous)
  have hd : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ d U := fun x hx =>
    (Manifold.contMDiffAt_mfderiv_apply (D.isGradientLike.2.1 x)
      (hV₀.contMDiffAt (e.open_baseSet.mem_nhds hx.1))).contMDiffWithinAt
  let V : ∀ x, TangentSpace (𝓡∂ 3) x := fun x => V₀ x + (-(d x / g x)) • D.field x
  refine ⟨U, V, hU, ⟨hb, D.mfderiv_height_field_pos_of_eq_zero h0⟩, ?_, ?_, fun x hx => ?_⟩
  · refine (hV₀.mono inter_subset_left).add_section ?_
    refine ContMDiffOn.smul_section (fun x hx => ?_) D.isGradientLike.1.contMDiffOn
    simp only [div_eq_mul_inv]
    exact ((hd x hx).smul ((contDiffAt_inv ℝ hx.2.ne').contMDiffAt.comp_contMDiffWithinAt x
      (hg x).contMDiffWithinAt)).neg
  · have hq : V₀ q = v := by
      simp only [V₀, Bundle.Trivialization.symmL_apply _ hb, y]
      exact e.symm_apply_apply_mk hb v
    have hd0 : d q = 0 := by simp only [d, hq]; exact hv
    simp [V, hq, hd0]
  · show (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x) (V₀ x + (-(d x / g x)) • D.field x) = (0 : ℝ)
    rw [map_add, map_smul]
    show d x + (-(d x / g x)) * g x = 0
    have hne : g x ≠ 0 := hx.2.ne'
    field_simp
    ring

/-- The function `φ` cuts out the edges `E` on the open set `O` around their closure, away from
the edges `E'`, and increases there along the field `W`; the weight `θ` lives in `O` and is one on
the closure of `E`. -/
structure IsEdgeWeight (C : SurfaceCut D.Surface) (E E' : Set D.Surface)
    (W : ∀ x : M, TangentSpace (𝓡∂ 3) x) (O : Set M) (φ θ : M → ℝ) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen O
  /-- It contains the closure of the edges. -/
  subset : closure (D.inclusion '' E) ⊆ O
  /-- It avoids the other edges. -/
  disjoint : Disjoint O (closure (D.inclusion '' E'))
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ
  /-- The weight is smooth. -/
  contMDiff_weight : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ θ
  /-- The weight takes values in `[0, 1]`. -/
  mem_Icc : ∀ x, θ x ∈ Icc (0 : ℝ) 1
  /-- The weight is one on the closure of the edges. -/
  eq_one : ∀ x ∈ closure (D.inclusion '' E), θ x = 1
  /-- The weight lives in the set. -/
  tsupport_subset : tsupport θ ⊆ O
  /-- The function tells the edges and the sides on the level. -/
  sign : ∀ p, D.inclusion p ∈ O → (p ∈ E ↔ φ (D.inclusion p) = 0) ∧
    (p ∈ C.region ↔ 0 ≤ φ (D.inclusion p))
  /-- The function vanishes on the closure of the edges. -/
  eq_zero : ∀ x ∈ closure (D.inclusion '' E), φ x = 0
  /-- The function increases along the field. -/
  pos : ∀ x ∈ O, 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ x (W x))

namespace IsAdaptedTo

variable {D} {C : SurfaceCut D.Surface} {S : DecomposingSurface γ} (ha : D.IsAdaptedTo C S)
include ha

omit ha in
/-- Points of the closure of the image of a set of the surface have height zero. -/
theorem height_eq_zero_of_mem_closure {T : Set D.Surface} {q : M}
    (hq : q ∈ closure (D.inclusion '' T)) : D.height q = 0 :=
  closure_minimal (by rintro _ ⟨p, -, rfl⟩; exact (D.range_inclusion.subset ⟨p, rfl⟩).2)
    (isClosed_eq D.isGradientLike.2.1.continuous continuous_const) hq

/-- An edge at a point of its closure, with a level-tangent field across it. -/
theorem exists_edgeChart {E : Set D.Surface} (hE : E = C.edgeA ∨ E = C.edgeB) {q : M}
    (hq : q ∈ closure (D.inclusion '' E)) :
    ∃ (O : Set M) (φ : M → ℝ) (V : ∀ x, TangentSpace (𝓡∂ 3) x), IsOpen O ∧ q ∈ O ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ O ∧
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 3) M)) O ∧
      (∀ p, D.inclusion p ∈ O → (p ∈ E ↔ φ (D.inclusion p) = 0) ∧
        (p ∈ C.region ↔ 0 ≤ φ (D.inclusion p))) ∧
      (∀ x ∈ O, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x (V x)) = 0 ∧
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ x (V x))) ∧
      (q ∈ (𝓡∂ 3).boundary M → ¬ Manifold.IsOutwardPointing (𝓡∂ 3) q (V q) ∧
        ¬ Manifold.IsOutwardPointing (𝓡∂ 3) q (-V q)) := by
  obtain ⟨O, φ, v, hO, hqO, hφ, hsign, hv, hb, hφv⟩ := ha.edge_smooth E hE q hq
  obtain ⟨U, V, hU, hqU, hV, hVq, hVt⟩ :=
    D.exists_levelField (height_eq_zero_of_mem_closure hq) hv
  let d : M → ℝ := fun x => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ x (V x)
  have hd : ContinuousOn d (O ∩ U) := fun x hx =>
    (Manifold.contMDiffAt_mfderiv_apply (hφ.contMDiffAt (hO.mem_nhds hx.1))
      (hV.contMDiffAt (hU.mem_nhds hx.2))).continuousAt.continuousWithinAt
  have hpos : 0 < d q := by simp only [d, hVq]; exact hφv
  refine ⟨(O ∩ U) ∩ d ⁻¹' Ioi 0, φ, V, hd.isOpen_inter_preimage (hO.inter hU) isOpen_Ioi,
    ⟨⟨hqO, hqU⟩, hpos⟩, hφ.mono fun x hx => hx.1.1, hV.mono fun x hx => hx.1.2,
    fun p hp => hsign p hp.1.1, fun x hx => ⟨hVt x hx.1.2, hx.2⟩, ?_⟩
  rw [hVq]
  exact hb

/-- The closures of the two kinds of edges in the manifold are disjoint. -/
theorem disjoint_closure_edges :
    Disjoint (closure (D.inclusion '' C.edgeA)) (closure (D.inclusion '' C.edgeB)) := by
  rw [disjoint_left]
  intro q hqA hqB
  obtain ⟨O, φ, V, hO, hqO, hφ, -, hsign, hV, -⟩ := ha.exists_edgeChart (Or.inl rfl) hqA
  obtain ⟨O', φ', V', hO', hqO', hφ', -, hsign', -, -⟩ := ha.exists_edgeChart (Or.inr rfl) hqB
  obtain ⟨_, ⟨hxO, hxO'⟩, p, hp, rfl⟩ :=
    mem_closure_iff.1 hqA (O ∩ O') (hO.inter hO') ⟨hqO, hqO'⟩
  obtain ⟨σ, hσ0, hσc, hσd⟩ := D.exists_levelCurve (hV _ hxO).1
  have hd := hσd φ ((hφ.contMDiffAt (hO.mem_nhds hxO)).mdifferentiableAt (by simp))
  have h0 : φ (D.inclusion (σ 0)) = 0 := by rw [hσ0]; exact (hsign p hxO).1.1 hp
  have h1 : 0 < φ' (D.inclusion p) :=
    lt_of_le_of_ne ((hsign' p hxO').2.1 (C.edgeA_subset hp)) fun h =>
      disjoint_left.1 C.disjoint_edges hp ((hsign' p hxO').1.2 h.symm)
  have hcont : ContinuousAt (fun t => D.inclusion (σ t)) 0 :=
    D.contMDiff.continuous.continuousAt.comp hσc
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), D.inclusion (σ t) ∈ O ∧ D.inclusion (σ t) ∈ O' ∧
      0 < φ' (D.inclusion (σ t)) := by
    have hw : D.inclusion (σ 0) ∈ O ∩ O' ∩ φ' ⁻¹' Ioi 0 := by
      rw [hσ0]; exact ⟨⟨hxO, hxO'⟩, h1⟩
    filter_upwards [hcont.preimage_mem_nhds
      (((hφ'.continuousOn.mono inter_subset_right).isOpen_inter_preimage (hO.inter hO')
        isOpen_Ioi).mem_nhds hw)] with t ht
    exact ⟨ht.1.1, ht.1.2, ht.2⟩
  have hsl : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope (φ ∘ D.inclusion ∘ σ) 0 t :=
    hd.tendsto_slope.eventually (lt_mem_nhds (hV _ hxO).2)
  obtain ⟨t, ⟨⟨htO, htO', ht1⟩, ht2⟩, ht0 : t < 0⟩ :=
    (((hev.filter_mono nhdsWithin_le_nhds).and
      (hsl.filter_mono (nhdsLT_le_nhdsNE (0 : ℝ)))).and self_mem_nhdsWithin).exists
  rw [slope_def_field] at ht2
  simp only [comp_apply, h0, sub_zero] at ht2
  have hneg : φ (D.inclusion (σ t)) < 0 := by
    rcases div_pos_iff.1 ht2 with ⟨-, h⟩ | ⟨h, -⟩
    · linarith
    · exact h
  exact hneg.not_ge ((hsign _ htO).2.1 ((hsign' _ htO').2.2 ht1.le))

omit ha in
/-- Along a field crossing an edge in one chart the function of another chart does not
decrease. -/
theorem mfderiv_nonneg_of_mem_closure {E : Set D.Surface} {O O' : Set M} (hO : IsOpen O)
    (hO' : IsOpen O') {φ φ' : M → ℝ} {V : ∀ x, TangentSpace (𝓡∂ 3) x}
    (hφ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ O) (hφ' : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ' O')
    (hV : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 3) M)) O)
    (hsign : ∀ p, D.inclusion p ∈ O → (p ∈ E ↔ φ (D.inclusion p) = 0) ∧
      (p ∈ C.region ↔ 0 ≤ φ (D.inclusion p)))
    (hsign' : ∀ p, D.inclusion p ∈ O' → (p ∈ E ↔ φ' (D.inclusion p) = 0) ∧
      (p ∈ C.region ↔ 0 ≤ φ' (D.inclusion p)))
    (hpos : ∀ x ∈ O, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x (V x)) = 0 ∧
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ x (V x)))
    {q : M} (hq : q ∈ closure (D.inclusion '' E)) (hqO : q ∈ O) (hqO' : q ∈ O') :
    0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ' q (V q)) := by
  set d : M → ℝ := fun x => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ' x (V x)
  have hc : ContinuousAt d q := (Manifold.contMDiffAt_mfderiv_apply
    (hφ'.contMDiffAt (hO'.mem_nhds hqO')) (hV.contMDiffAt (hO.mem_nhds hqO))).continuousAt
  refine not_lt.1 fun hlt => ?_
  obtain ⟨U, hUd, hU, hqU⟩ := mem_nhds_iff.1 (hc (Iio_mem_nhds hlt))
  obtain ⟨_, ⟨⟨hxU, hxO⟩, hxO'⟩, p, hp, rfl⟩ :=
    mem_closure_iff.1 hq (U ∩ O ∩ O') ((hU.inter hO).inter hO') ⟨⟨hqU, hqO⟩, hqO'⟩
  obtain ⟨σ, hσ0, hσc, hσd⟩ := D.exists_levelCurve (hpos _ hxO).1
  have hd := hσd φ ((hφ.contMDiffAt (hO.mem_nhds hxO)).mdifferentiableAt (by simp))
  have hd' := hσd φ' ((hφ'.contMDiffAt (hO'.mem_nhds hxO')).mdifferentiableAt (by simp))
  have hcont : ContinuousAt (fun t => D.inclusion (σ t)) 0 :=
    D.contMDiff.continuous.continuousAt.comp hσc
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), D.inclusion (σ t) ∈ O ∩ O' := by
    have hw : D.inclusion (σ 0) ∈ O ∩ O' := by rw [hσ0]; exact ⟨hxO, hxO'⟩
    exact hcont.preimage_mem_nhds ((hO.inter hO').mem_nhds hw)
  have h0 : φ (D.inclusion (σ 0)) = 0 := by rw [hσ0]; exact (hsign p hxO).1.1 hp
  have h0' : φ' (D.inclusion (σ 0)) = 0 := by rw [hσ0]; exact (hsign' p hxO').1.1 hp
  have hsl : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope (φ ∘ D.inclusion ∘ σ) 0 t :=
    hd.tendsto_slope.eventually (lt_mem_nhds (hpos _ hxO).2)
  have hsl' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope (φ' ∘ D.inclusion ∘ σ) 0 t < 0 :=
    hd'.tendsto_slope.eventually (gt_mem_nhds (hUd hxU))
  obtain ⟨t, ⟨⟨htO, h1⟩, h2⟩, ht0 : 0 < t⟩ :=
    ((((hev.filter_mono nhdsWithin_le_nhds).and
      (hsl.filter_mono (nhdsGT_le_nhdsNE (0 : ℝ)))).and
      (hsl'.filter_mono (nhdsGT_le_nhdsNE (0 : ℝ)))).and self_mem_nhdsWithin).exists
  rw [slope_def_field] at h1 h2
  simp only [comp_apply, h0, h0', sub_zero] at h1 h2
  have hp1 : 0 < φ (D.inclusion (σ t)) := by
    rcases div_pos_iff.1 h1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · linarith
  have hp2 : φ' (D.inclusion (σ t)) < 0 := by
    rcases div_neg_iff.1 h2 with ⟨-, h⟩ | ⟨h, -⟩
    · linarith
    · exact h
  exact hp2.not_ge ((hsign' _ htO.2).2.1 ((hsign _ htO.1).2.2 hp1.le))

omit ha in
/-- A field crossing an edge in one chart crosses it in every other. -/
theorem mfderiv_pos_of_mem_closure {E : Set D.Surface} {O O' : Set M} (hO : IsOpen O)
    (hO' : IsOpen O') {φ φ' : M → ℝ} {V V' : ∀ x, TangentSpace (𝓡∂ 3) x}
    (hφ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ O) (hφ' : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ' O')
    (hV : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 3) M)) O)
    (hV' : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => (⟨x, V' x⟩ : TangentBundle (𝓡∂ 3) M)) O')
    (hsign : ∀ p, D.inclusion p ∈ O → (p ∈ E ↔ φ (D.inclusion p) = 0) ∧
      (p ∈ C.region ↔ 0 ≤ φ (D.inclusion p)))
    (hsign' : ∀ p, D.inclusion p ∈ O' → (p ∈ E ↔ φ' (D.inclusion p) = 0) ∧
      (p ∈ C.region ↔ 0 ≤ φ' (D.inclusion p)))
    (hpos : ∀ x ∈ O, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x (V x)) = 0 ∧
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ x (V x)))
    (hpos' : ∀ x ∈ O', (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x (V' x)) = 0 ∧
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ' x (V' x)))
    {q : M} (hq : q ∈ closure (D.inclusion '' E)) (hqO : q ∈ O) (hqO' : q ∈ O') :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ' q (V q)) := by
  refine lt_of_le_of_ne
    (mfderiv_nonneg_of_mem_closure hO hO' hφ hφ' hV hsign hsign' hpos hq hqO hqO')
    fun h0 => ?_
  set a : ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ q (V q) with ha_def
  set b : ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ q (V' q) with hb_def
  have ha0 : 0 < a := (hpos q hqO).2
  set ε : ℝ := a / (2 * (|b| + 1)) with hε_def
  have hε : 0 < ε := by positivity
  let U : ∀ x, TangentSpace (𝓡∂ 3) x := fun x => V x + (-ε) • V' x
  have hU : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => (⟨x, U x⟩ : TangentBundle (𝓡∂ 3) M)) (O ∩ O') :=
    (hV.mono inter_subset_left).add_section
      ((hV'.mono inter_subset_right).const_smul_section (a := -ε))
  let d : M → ℝ := fun x => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ x (U x)
  have hd : ContinuousOn d (O ∩ O') := fun x hx =>
    (Manifold.contMDiffAt_mfderiv_apply (hφ.contMDiffAt (hO.mem_nhds hx.1))
      (hU.contMDiffAt ((hO.inter hO').mem_nhds hx))).continuousAt.continuousWithinAt
  have hlin : ∀ (g : M → ℝ) (x : M),
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x (U x)) =
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x (V x)) +
          (-ε) * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x (V' x)) := fun g x => by
    show (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x) (V x + (-ε) • V' x) = _
    rw [map_add, map_smul]
    rfl
  have hdq : 0 < d q := by
    have h1 : d q = a + (-ε) * b := hlin φ q
    rw [h1]
    nlinarith [le_abs_self b, abs_nonneg b, mul_div_cancel₀ a (show 2 * (|b| + 1) ≠ 0 by positivity),
      mul_le_mul_of_nonneg_left (le_abs_self b) hε.le]
  have := mfderiv_nonneg_of_mem_closure (O := (O ∩ O') ∩ d ⁻¹' Ioi 0)
    (hd.isOpen_inter_preimage (hO.inter hO') isOpen_Ioi) hO'
    (hφ.mono fun x hx => hx.1.1) hφ' (hU.mono inter_subset_left)
    (fun p hp => hsign p hp.1.1) hsign' (fun x hx => ⟨by
      rw [hlin, (hpos x hx.1.1).1, (hpos' x hx.1.2).1]; ring, hx.2⟩)
    hq ⟨⟨hqO, hqO'⟩, hdq⟩ hqO'
  rw [hlin, ← h0, zero_add] at this
  nlinarith [(hpos' q hqO').2]

/-- Each kind of edge is cut out near its closure by one function, with vectors across it. -/
theorem exists_edgeFunction {E : Set D.Surface} (hE : E = C.edgeA ∨ E = C.edgeB) :
    ∃ (O : Set M) (φ : M → ℝ), IsOpen O ∧ closure (D.inclusion '' E) ⊆ O ∧
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ ∧
      (∀ p, D.inclusion p ∈ O → (p ∈ E ↔ φ (D.inclusion p) = 0) ∧
        (p ∈ C.region ↔ 0 ≤ φ (D.inclusion p))) ∧
      (∀ q ∈ closure (D.inclusion '' E), φ q = 0) ∧
      ∀ q ∈ closure (D.inclusion '' E), ∃ v : TangentSpace (𝓡∂ 3) q,
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q v) = 0 ∧
        (q ∈ (𝓡∂ 3).boundary M → ∀ s : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ s → (∀ x, 0 ≤ s x) →
          s q = 0 → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s q ≠ 0 →
            0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s q v)) ∧
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ q v) := by
  classical
  set K := closure (D.inclusion '' E)
  have hK : IsCompact K := isClosed_closure.isCompact
  have hh : ∀ q : K, _ := fun q => ha.exists_edgeChart hE q.2
  choose O φ V hO hqO hφ hV hsign hVpos hVb using hh
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover O hO fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, hqO _⟩
  let idx : Fin t.card → K := fun i => (t.equivFin.symm i : K)
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) isClosed_closure
    (fun i => O (idx i)) (fun i => hO _) (show K ⊆ ⋃ i, O (idx i) from fun x hx => by
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨t.equivFin ⟨j, hj⟩, by simpa [idx] using hxj⟩)
  let g : Fin t.card → M → ℝ := fun i x => ψ i x * φ (idx i) x
  have hg : ∀ i, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (g i) := fun i =>
    ψ.contMDiff_smul fun x hx => (hφ (idx i)).contMDiffAt ((hO _).mem_nhds (hψ i hx))
  let Φ : M → ℝ := ∑ i, g i
  have hΦ : ∀ x, Φ x = ∑ i, ψ i x * φ (idx i) x := fun x => Finset.sum_apply x _ g
  have hmem : ∀ i x, ψ i x ≠ 0 → x ∈ O (idx i) := fun i x hx => hψ i (subset_tsupport _ hx)
  set W := {x | 0 < ∑ i, ψ i x}
  have hW : IsOpen W :=
    isOpen_lt continuous_const (continuous_finsetSum _ fun i _ => (ψ i).contMDiff.continuous)
  have hKW : K ⊆ W := fun x hx => by
    obtain ⟨i, hi⟩ := ψ.exists_pos_of_mem hx
    exact Finset.sum_pos' (fun j _ => ψ.nonneg j x) ⟨i, Finset.mem_univ i, hi⟩
  have hzero : ∀ q ∈ K, ∀ i, q ∈ O (idx i) → φ (idx i) q = 0 := fun q hq i hi => by
    by_contra hne
    obtain ⟨_, ⟨hx, hxne⟩, p, hp, rfl⟩ := mem_closure_iff.1 hq _
      ((hφ (idx i)).continuousOn.isOpen_inter_preimage (hO _) isOpen_ne) ⟨hi, hne⟩
    exact hxne ((hsign _ p hx).1.1 hp)
  refine ⟨W, Φ, hW, hKW, ?_, fun p hp => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · intro x
    have h : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun x => ∑ i, g i x) x :=
      contMDiffAt_finsetSum fun i _ => hg i x
    exact h.congr_of_eventuallyEq (.of_forall fun y => Finset.sum_apply y _ g)
  · set x := D.inclusion p
    obtain ⟨j, hj⟩ : ∃ j, (0 : ℝ) < ψ j x := by
      by_contra! hcon
      exact (show 0 < ∑ i, ψ i x from hp).not_ge (Finset.sum_nonpos fun i _ => hcon i)
    have hjO := hmem j x hj.ne'
    by_cases hr : p ∈ C.region
    · have hnn : ∀ i ∈ Finset.univ, 0 ≤ ψ i x * φ (idx i) x := fun i _ => by
        by_cases hi : ψ i x = 0
        · rw [hi, zero_mul]
        · exact mul_nonneg (ψ.nonneg i x) ((hsign _ p (hmem i x hi)).2.1 hr)
      refine ⟨⟨fun hpE => ?_, fun h => ?_⟩, iff_of_true hr ?_⟩
      · rw [hΦ]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : ψ i x = 0
        · rw [hi, zero_mul]
        · rw [(hsign _ p (hmem i x hi)).1.1 hpE, mul_zero]
      · rw [hΦ, Finset.sum_eq_zero_iff_of_nonneg hnn] at h
        exact (hsign _ p hjO).1.2 ((mul_eq_zero.1 (h j (Finset.mem_univ j))).resolve_left hj.ne')
      · rw [hΦ]; exact Finset.sum_nonneg hnn
    · have hneg : Φ x < 0 := by
        rw [hΦ]
        refine Finset.sum_neg' (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
        · by_cases hi : ψ i x = 0
          · rw [hi, zero_mul]
          · exact mul_nonpos_of_nonneg_of_nonpos (ψ.nonneg i x)
              (not_le.1 fun h => hr ((hsign _ p (hmem i x hi)).2.2 h)).le
        · exact mul_neg_of_pos_of_neg hj (not_le.1 fun h => hr ((hsign _ p hjO).2.2 h))
      refine ⟨iff_of_false (fun hpE => hr ?_) hneg.ne, iff_of_false hr hneg.not_ge⟩
      rcases hE with rfl | rfl
      exacts [C.edgeA_subset hpE, C.edgeB_subset hpE]
  · rw [hΦ]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : ψ i q = 0
    · rw [hi, zero_mul]
    · rw [hzero q hq i (hmem i q hi), mul_zero]
  · obtain ⟨j, hj⟩ := ψ.exists_pos_of_mem hq
    have hjO := hmem j q hj.ne'
    obtain ⟨O', φ', V', hO', hqO', hφ', hV', hsign', hV'pos, hV'b⟩ := ha.exists_edgeChart hE hq
    refine ⟨V' q, (hV'pos q hqO').1, fun hb s hs hs0 hsq hne => ?_, ?_⟩
    · by_contra hlt
      refine (hV'b hb).1 ((Manifold.isOutwardPointing_iff_mfderiv_neg hb
        ((hs q).mdifferentiableAt (by simp)) (fun x => hsq.le.trans (hs0 x)) hne _).2 ?_)
      exact not_le.1 hlt
    · let v : EuclideanSpace ℝ (Fin 3) := V' q
      let G : Fin t.card → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun i =>
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (g i) q
      have hsum := HasMFDerivAt.sum (t := Finset.univ)
        fun i _ => ((hg i q).mdifferentiableAt (by simp)).hasMFDerivAt
      have heval : (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
          mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) Φ q) v = ∑ i, G i v := by
        rw [hsum.mfderiv]
        exact sum_apply _ G v
      show (0 : ℝ) < (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) Φ q) v
      rw [heval]
      have hGi : ∀ i, q ∈ O (idx i) → G i v =
          ψ i q * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (φ (idx i)) q (V' q)) := fun i hi => by
        have h := ((ψ i).contMDiff q).mdifferentiableAt (by simp) |>.hasMFDerivAt.mul
          (((hφ (idx i)).contMDiffAt ((hO _).mem_nhds hi)).mdifferentiableAt (by simp)).hasMFDerivAt
        show (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (g i) q) v = _
        rw [show g i = (⇑(ψ i)) * φ (idx i) from rfl, h.mfderiv, hzero q hq i hi]
        let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (φ (idx i)) q
        let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (⇑(ψ i)) q
        show (ψ i q • A + (0 : ℝ) • B) v = ψ i q * A v
        simp
      have hG0 : ∀ i, q ∉ tsupport (ψ i) → G i v = 0 := fun i hi => by
        have h : g i =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hi] with x hx
          simp [g, image_eq_zero_of_notMem_tsupport hx]
        show (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (g i) q) v = _
        rw [h.mfderiv_eq, mfderiv_const]
        rfl
      refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
      · by_cases hi : q ∈ tsupport (ψ i)
        · rw [hGi i (hψ i hi)]
          exact mul_nonneg (ψ.nonneg i q) (mfderiv_nonneg_of_mem_closure hO' (hO _) hφ'
            (hφ _) hV' hsign' (hsign _) hV'pos hq hqO' (hψ i hi))
        · exact (hG0 i hi).ge
      · rw [hGi j hjO]
        exact mul_pos hj (mfderiv_pos_of_mem_closure hO' (hO _) hφ' (hφ _) hV' (hV _) hsign'
          (hsign _) hV'pos (hVpos _) hq hqO' hjO)

omit ha in
/-- At a boundary point of level zero some vector tangent to the level points inwards. -/
theorem exists_inward {s : M → ℝ} (hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ s) (hs0 : ∀ x, 0 ≤ s x)
    (hsb : ∀ x, s x = 0 ↔ x ∈ (𝓡∂ 3).boundary M) {q : M} (hq : q ∈ (𝓡∂ 3).boundary M)
    (hne : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s q ≠ 0) (h0 : D.height q = 0) :
    ∃ u : TangentSpace (𝓡∂ 3) q, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q u) = 0 ∧
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s q u) := by
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing (I := 𝓡∂ 3) hq
  let S : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s q
  let F : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q
  let w : EuclideanSpace ℝ (Fin 3) := D.field q
  let ν' : EuclideanSpace ℝ (Fin 3) := ν
  have hν0 : S ν' < 0 := (Manifold.isOutwardPointing_iff_mfderiv_neg hq
    ((hs q).mdifferentiableAt (by simp)) (fun x => ((hsb q).2 hq).le.trans (hs0 x)) hne ν).1 hν
  have hFw : 0 < F w := D.mfderiv_height_field_pos_of_eq_zero h0
  have hSw : S w = 0 := D.mfderiv_field_eq_zero_of_boundary hs (fun x hx => (hsb x).2 hx) hq h0
  refine ⟨(-ν' + (F ν' / F w) • w : EuclideanSpace ℝ (Fin 3)), ?_, ?_⟩
  · show F (-ν' + (F ν' / F w) • w) = 0
    rw [map_add, map_neg, map_smul, smul_eq_mul, div_mul_cancel₀ _ hFw.ne', neg_add_cancel]
  · show 0 < S (-ν' + (F ν' / F w) • w)
    rw [map_add, map_neg, map_smul, hSw, smul_zero, add_zero]
    linarith

omit ha in
/-- A vector tangent to the level at a point of an edge closure crossing it can be made to point
inwards at the boundary. -/
theorem exists_edgeVector {E : Set D.Surface} {φ s : M → ℝ}
    (hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ s) (hs0 : ∀ x, 0 ≤ s x)
    (hsb : ∀ x, s x = 0 ↔ x ∈ (𝓡∂ 3).boundary M)
    (hsd : ∀ x ∈ (𝓡∂ 3).boundary M, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s x ≠ 0)
    (hv : ∀ q ∈ closure (D.inclusion '' E), ∃ v : TangentSpace (𝓡∂ 3) q,
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q v) = 0 ∧
      (q ∈ (𝓡∂ 3).boundary M → ∀ s : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ s → (∀ x, 0 ≤ s x) →
        s q = 0 → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s q ≠ 0 →
          0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s q v)) ∧
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ q v))
    {q : M} (hq : q ∈ closure (D.inclusion '' E)) :
    ∃ v : TangentSpace (𝓡∂ 3) q, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q v) = 0 ∧
      (q ∈ (𝓡∂ 3).boundary M → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s q v)) ∧
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ q v) := by
  obtain ⟨v, hv0, hvs, hvφ⟩ := hv q hq
  by_cases hb : q ∈ (𝓡∂ 3).boundary M
  swap; · exact ⟨v, hv0, fun h => absurd h hb, hvφ⟩
  have h0 := height_eq_zero_of_mem_closure hq
  obtain ⟨u, hu0, hus⟩ := exists_inward hs hs0 hsb hb (hsd q hb) h0
  let S : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s q
  let F : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ q
  let u' : EuclideanSpace ℝ (Fin 3) := u
  let v' : EuclideanSpace ℝ (Fin 3) := v
  obtain ⟨ε, hε, hεP⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < P v' + ε * P u' := by
    refine ⟨P v' / (2 * (|P u'| + 1)), div_pos hvφ (by positivity), ?_⟩
    have hne : 2 * (|P u'| + 1) ≠ 0 := by positivity
    have h1 : 0 < P v' := hvφ
    rw [div_mul_eq_mul_div, add_div' _ _ _ hne]
    exact div_pos (by nlinarith [neg_abs_le (P u'), abs_nonneg (P u')]) (by positivity)
  refine ⟨(v' + ε • u' : EuclideanSpace ℝ (Fin 3)), ?_, fun _ => ?_, ?_⟩
  · show F (v' + ε • u') = 0
    rw [map_add, map_smul, show F v' = 0 from hv0, show F u' = 0 from hu0, smul_zero, add_zero]
  · show 0 < S (v' + ε • u')
    have h1 : 0 ≤ S v' := hvs hb s hs hs0 ((hsb q).2 hb) (hsd q hb)
    have h2 : 0 < S u' := hus
    rw [map_add, map_smul, smul_eq_mul]
    linarith [mul_pos hε h2]
  · show 0 < P (v' + ε • u')
    rw [map_add, map_smul, smul_eq_mul]
    exact hεP

omit ha in
/-- A weight for one kind of edge and a field along which its function increases. -/
theorem exists_edgeWeight {E E' : Set D.Surface} {W : ∀ x : M, TangentSpace (𝓡∂ 3) x}
    (hW : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡∂ 3) M))
    (hd : Disjoint (closure (D.inclusion '' E)) (closure (D.inclusion '' E'))) {O : Set M}
    {φ : M → ℝ} (hO : IsOpen O) (hEO : closure (D.inclusion '' E) ⊆ O)
    (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ)
    (hsign : ∀ p, D.inclusion p ∈ O → (p ∈ E ↔ φ (D.inclusion p) = 0) ∧
      (p ∈ C.region ↔ 0 ≤ φ (D.inclusion p)))
    (hzero : ∀ q ∈ closure (D.inclusion '' E), φ q = 0)
    (hpos : ∀ q ∈ closure (D.inclusion '' E),
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ q (W q))) :
    ∃ O' θ, D.IsEdgeWeight C E E' W O' φ θ := by
  let d : M → ℝ := fun x => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ x (W x)
  have hdc : Continuous d := continuous_iff_continuousAt.2 fun x =>
    (Manifold.contMDiffAt_mfderiv_apply (hφ x) (hW x)).continuousAt
  set O' := (O ∩ (closure (D.inclusion '' E'))ᶜ) ∩ d ⁻¹' Ioi 0
  have hO' : IsOpen O' :=
    (hO.inter isClosed_closure.isOpen_compl).inter (isOpen_Ioi.preimage hdc)
  obtain ⟨U, hU, hEU, hUO⟩ := normal_exists_closure_subset (s := closure (D.inclusion '' E))
    isClosed_closure hO' fun x hx => ⟨⟨hEO hx, disjoint_left.1 hd hx⟩, hpos x hx⟩
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 3) (n := ⊤)
    hU.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.2 hEU)
  refine ⟨O', θ, hO', hEU.trans (subset_closure.trans hUO), disjoint_left.2 fun x hx => hx.1.2,
    hφ, θ.contMDiff, hθ, hθ1, (closure_mono fun x hx => ?_).trans hUO,
    fun p hp => hsign p hp.1.1, hzero, fun x hx => hx.2⟩
  by_contra hxU
  exact hx (hθ0 hxU)

/-- **The field at the ends.**  A smooth field tangent to the level zero that points inwards at
the sutures and increases the functions of the edges near their closures. -/
theorem exists_endField :
    ∃ (s : M → ℝ) (W : ∀ x : M, TangentSpace (𝓡∂ 3) x),
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ s ∧ (∀ x, 0 ≤ s x) ∧
      (∀ x, s x = 0 ↔ x ∈ (𝓡∂ 3).boundary M) ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      (∀ x, D.height x = 0 →
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x (W x)) = 0) ∧
      (∀ x ∈ (𝓡∂ 3).boundary M, D.height x = 0 →
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s x (W x))) ∧
      (∃ O φ θ, D.IsEdgeWeight C C.edgeA C.edgeB W O φ θ) ∧
      ∃ O φ θ, D.IsEdgeWeight C C.edgeB C.edgeA W O φ θ := by
  classical
  obtain ⟨s, hs, hs0, hsb, hsd⟩ := exists_regular_boundaryFunction (M := M)
  obtain ⟨OA, φA, hOA, hAO, hφA, hsignA, hzeroA, hvA⟩ := ha.exists_edgeFunction (Or.inl rfl)
  obtain ⟨OB, φB, hOB, hBO, hφB, hsignB, hzeroB, hvB⟩ := ha.exists_edgeFunction (Or.inr rfl)
  set KA := closure (D.inclusion '' C.edgeA)
  set KB := closure (D.inclusion '' C.edgeB)
  set Y := {x | D.height x = 0}
  set G := (𝓡∂ 3).boundary M ∩ Y
  have hY : IsClosed Y := isClosed_eq D.isGradientLike.2.1.continuous continuous_const
  have hG : IsClosed G := by
    have : G = {x | s x = 0} ∩ Y := by ext x; simp [G, hsb]
    rw [this]
    exact (isClosed_eq hs.continuous continuous_const).inter hY
  let dd : (M → ℝ) → ∀ x : M, TangentSpace (𝓡∂ 3) x → ℝ := fun g x v =>
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x v
  let T : ∀ x : M, Set (TangentSpace (𝓡∂ 3) x) := fun x =>
    {v | (x ∈ Y → dd D.height x v = 0) ∧ (x ∈ G → 0 < dd s x v) ∧ (x ∈ KA → 0 < dd φA x v) ∧
      (x ∈ KB → 0 < dd φB x v)}
  have hT : ∀ x, Convex ℝ (T x) := fun x u hu v hv a b ha hb hab => by
    have hlin : ∀ g : M → ℝ, dd g x (a • u + b • v) = a * dd g x u + b * dd g x v := fun g => by
      show (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x) (a • u + b • v) = _
      rw [map_add, map_smul, map_smul]
      rfl
    have hp : ∀ y z : ℝ, 0 < y → 0 < z → 0 < a * y + b * z := fun y z hy hz =>
      convex_Ioi (0 : ℝ) hy hz ha hb hab
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [hlin]
    · rw [hu.1 h, hv.1 h]; ring
    · exact hp _ _ (hu.2.1 h) (hv.2.1 h)
    · exact hp _ _ (hu.2.2.1 h) (hv.2.2.1 h)
    · exact hp _ _ (hu.2.2.2 h) (hv.2.2.2 h)
  have hloc : ∀ q : M, ∃ U ∈ 𝓝 q, ∃ V : ∀ x : M, TangentSpace (𝓡∂ 3) x,
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 3) M)) U ∧ ∀ x ∈ U, V x ∈ T x := by
    intro q
    by_cases hqY : q ∈ Y
    swap
    · refine ⟨Yᶜ, hY.isOpen_compl.mem_nhds hqY, fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ _).contMDiffOn, fun x hx => ?_⟩
      exact ⟨fun h => absurd h hx, fun h => absurd h.2 hx,
        fun h => absurd (height_eq_zero_of_mem_closure h) hx,
        fun h => absurd (height_eq_zero_of_mem_closure h) hx⟩
    obtain ⟨v, hv0, hvs, hvA', hvB'⟩ : ∃ v : TangentSpace (𝓡∂ 3) q, dd D.height q v = 0 ∧
        (q ∈ G → 0 < dd s q v) ∧ (q ∈ KA → 0 < dd φA q v) ∧ (q ∈ KB → 0 < dd φB q v) := by
      by_cases hA : q ∈ KA
      · obtain ⟨v, h1, h2, h3⟩ := exists_edgeVector hs hs0 hsb hsd hvA hA
        exact ⟨v, h1, fun h => h2 h.1, fun _ => h3,
          fun h => absurd h (disjoint_left.1 ha.disjoint_closure_edges hA)⟩
      by_cases hB : q ∈ KB
      · obtain ⟨v, h1, h2, h3⟩ := exists_edgeVector hs hs0 hsb hsd hvB hB
        exact ⟨v, h1, fun h => h2 h.1, fun h => absurd h hA, fun _ => h3⟩
      by_cases hb : q ∈ (𝓡∂ 3).boundary M
      · obtain ⟨v, h1, h2⟩ := exists_inward hs hs0 hsb hb (hsd q hb) hqY
        exact ⟨v, h1, fun _ => h2, fun h => absurd h hA, fun h => absurd h hB⟩
      · exact ⟨0, map_zero _, fun h => absurd h.1 hb, fun h => absurd h hA,
          fun h => absurd h hB⟩
    obtain ⟨U, V, hU, hqU, hV, hVq, hVt⟩ := D.exists_levelField hqY hv0
    have hopen : ∀ (K : Set M) (g : M → ℝ), IsClosed K → ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g →
        IsOpen (U ∩ Kᶜ ∪ U ∩ (fun x => dd g x (V x)) ⁻¹' Ioi 0) := fun K g hK hg =>
      (hU.inter hK.isOpen_compl).union (ContinuousOn.isOpen_inter_preimage (fun x hx =>
        (Manifold.contMDiffAt_mfderiv_apply (hg x)
          (hV.contMDiffAt (hU.mem_nhds hx))).continuousAt.continuousWithinAt) hU isOpen_Ioi)
    have hmem : ∀ (K : Set M) (g : M → ℝ), (q ∈ K → 0 < dd g q v) →
        q ∈ U ∩ Kᶜ ∪ U ∩ (fun x => dd g x (V x)) ⁻¹' Ioi 0 := fun K g h => by
      by_cases hK : q ∈ K
      · exact Or.inr ⟨hqU, show 0 < dd g q (V q) by rw [hVq]; exact h hK⟩
      · exact Or.inl ⟨hqU, hK⟩
    have hKA : IsClosed KA := isClosed_closure
    have hKB : IsClosed KB := isClosed_closure
    refine ⟨_, inter_mem ((hopen G s hG hs).mem_nhds (hmem G s hvs))
      (inter_mem ((hopen KA φA hKA hφA).mem_nhds (hmem KA φA hvA'))
        ((hopen KB φB hKB hφB).mem_nhds (hmem KB φB hvB'))), V,
      hV.mono fun x hx => hx.1.elim (fun h => h.1) fun h => h.1, fun x hx => ?_⟩
    have hxU : x ∈ U := hx.1.elim (fun h => h.1) fun h => h.1
    exact ⟨fun _ => hVt x hxU, fun h => (hx.1.resolve_left fun h' => h'.2 h).2,
      fun h => (hx.2.1.resolve_left fun h' => h'.2 h).2,
      fun h => (hx.2.2.resolve_left fun h' => h'.2 h).2⟩
  obtain ⟨W, hW⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡∂ 3) (n := ⊤)
    (fun x : M => TangentSpace (𝓡∂ 3) x) T hT hloc
  obtain ⟨OA', θA, hA'⟩ := exists_edgeWeight W.contMDiff ha.disjoint_closure_edges hOA hAO
    hφA hsignA hzeroA fun x hx => (hW x).2.2.1 hx
  obtain ⟨OB', θB, hB'⟩ := exists_edgeWeight W.contMDiff ha.disjoint_closure_edges.symm hOB
    hBO hφB hsignB hzeroB fun x hx => (hW x).2.2.2 hx
  exact ⟨s, W, hs, hs0, hsb, W.contMDiff, fun x hx => (hW x).1 hx,
    fun x hb hx => (hW x).2.1 ⟨hb, hx⟩, ⟨OA', φA, θA, hA'⟩, OB', φB, θB, hB'⟩

end IsAdaptedTo

end BalancedDiagram

end Sutured
