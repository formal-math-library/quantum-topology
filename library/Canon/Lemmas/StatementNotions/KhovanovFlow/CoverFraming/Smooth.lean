/-
Smooth framings of the flow category of a diagram on the cube.
-/
import Canon.Lemmas.Analysis.Calculus.AlongConvex
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.StatementNotions.FlowCategory.Compact
import Canon.Lemmas.StatementNotions.KhovanovFlow.CoverFraming

/-!
# Smooth framings of the flow category of a diagram on the cube

The flow category of a diagram on the cube has permutohedra as its spaces of morphisms.  A family of
framed neat immersions that is smooth near every morphism is given by smooth maps on neighbourhoods
of the permutohedra.

## Main results

* `StatementNotions.IsSmoothFraming.isFramedFamily`: a family that is smooth near every morphism is
  given by smooth maps on neighbourhoods of the permutohedra.
* `StatementNotions.IsSmoothFraming.isFramedFamily_id`: the same for the cube flow category itself.
-/

universe u

open CategoryTheory Set Topology
open scoped ContDiff Manifold

namespace StatementNotions

open FlowCategory

variable {n N b : ℕ} {d : Fin N → ℕ}

/-- The conditions on a framed neat immersion depend only on the derivative along the space. -/
theorem FlowCategory.IsNeatAt.congr {l m : ℕ} {V : Submodule ℝ (Fin n → ℝ)}
    {D D' : (Fin n → ℝ) →L[ℝ] FlowSpace d} {v : FlowSpace d}
    {w : (Σ i : Fin N, Fin (d i)) → FlowSpace d} (h : IsNeatAt l m V D v w)
    (hD : ∀ τ ∈ V, D τ = D' τ) : IsNeatAt l m V D' v w := by
  have hV : V.map D.toLinearMap = V.map D'.toLinearMap := by
    ext z
    exact ⟨fun ⟨τ, hτ, e⟩ => ⟨τ, hτ, (hD τ hτ).symm.trans e⟩,
      fun ⟨τ, hτ, e⟩ => ⟨τ, hτ, (hD τ hτ).trans e⟩⟩
  unfold IsNeatAt at h ⊢
  rw [← hV]
  exact ⟨fun τ hτ h0 => h.1 τ hτ ((hD τ hτ).trans h0), h.2⟩

variable {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

/-- **Smoothness near every morphism is smoothness on the permutohedra**: a smooth family of framed
neat immersions of the flow category of a diagram over the cube flow category is a smooth family of
framed neat immersions of the flow category. -/
theorem IsSmoothFraming.isFramedFamily
    {H : unitInterval → FlowFraming (FlowCategory F) (fun x => ((toCube F).obj x).level b) d}
    (h : IsSmoothFraming (toCube F) b H) :
    IsFramedFamily b (fun t => (H t).immersion) fun t => (H t).frame := by
  classical
  refine ⟨fun t x y f => ⟨(H t).isBetween_immersion f, (H t).isBetween_frame f,
    (H t).frame_eq_zero f, fun z g => ⟨(H t).immersion_comp f g, funext ((H t).frame_comp f g)⟩,
    (H t).immersion_nonneg f, (H t).immersion_eq_zero_iff f⟩, fun x y s => ?_⟩
  let S := dropped x.vertex y.vertex
  let K : Set (ℝ × (Fin n → ℝ)) := Icc 0 1 ×ˢ permutohedron S
  have hK : IsClosed K := isClosed_Icc.prod (isCompact_permutohedron _).isClosed
  -- the points and the vectors as one function on the product of the interval and the permutohedron
  let c (q : K) : unitInterval × (x ⟶ y) := (⟨q.1.1, q.2.1⟩, (s, ⟨q.1.2, q.2.2⟩))
  have hc : Continuous c :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_const.prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk _) :
        Continuous fun q : K => ((s, ⟨q.1.2, q.2.2⟩) : x.Sheet y × permutohedron S))
  let g (q : ℝ × (Fin n → ℝ)) : FlowSpace d × ((Σ i : Fin N, Fin (d i)) → FlowSpace d) :=
    if hq : q ∈ K then
      ((H (c ⟨q, hq⟩).1).immersion (c ⟨q, hq⟩).2, (H (c ⟨q, hq⟩).1).frame (c ⟨q, hq⟩).2) else 0
  have key : ∀ q ∈ K, ∃ (U : Set (ℝ × (Fin n → ℝ)))
      (v : ℝ × (Fin n → ℝ) → FlowSpace d × ((Σ i : Fin N, Fin (d i)) → FlowSpace d)),
      IsOpen U ∧ q ∈ U ∧ ContDiffOn ℝ ∞ v U ∧ v =ᶠ[𝓝[K] q] g ∧
        IsNeatAt (y.level b) (x.level b) (vectorSpan ℝ (permutohedron S))
          (fderiv ℝ (fun p => (v (q.1, p)).1) q.2) (g q).1 (g q).2 := by
    rintro q hq
    obtain ⟨U, v, w, hU, hqU, hv, hw, he, hn⟩ := h (c ⟨q, hq⟩).1 (c ⟨q, hq⟩).2
    refine ⟨U, fun r => (v r, fun k => w k r), hU, hqU, hv.prodMk (contDiffOn_pi.2 hw),
      (eventually_nhds_subtype_iff K ⟨q, hq⟩ fun r => (v r, fun k => w k r) = g r).1 ?_, ?_⟩
    · filter_upwards [hc.continuousAt.eventually he] with r hr
      exact (Prod.ext hr.1 (funext hr.2)).trans (dif_pos r.2).symm
    · simp only [g, dif_pos hq]
      exact hn
  obtain ⟨v, hv, hvg⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓘(ℝ, ℝ × (Fin n → ℝ)))
    hK fun q hq => by
      obtain ⟨U, v, hU, hqU, hv, he, -⟩ := key q hq
      obtain ⟨U', hU', he⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 he
      exact ⟨U ∩ U', Filter.inter_mem (hU.mem_nhds hqU) hU', v,
        (hv.mono inter_subset_left).contMDiffOn, fun r hr => he ⟨hr.1.2, hr.2⟩⟩
  rw [contMDiff_iff_contDiff] at hv
  refine ⟨univ, fun q => (v q).1, fun k q => (v q).2 k, isOpen_univ, hv.fst.contDiffOn,
    fun k => (contDiff_pi.1 hv.snd k).contDiffOn, fun t p => ?_⟩
  have hq : ((t : ℝ), (p : Fin n → ℝ)) ∈ K := ⟨t.2, p.2⟩
  have hg := (hvg hq).trans (dif_pos hq)
  obtain ⟨U, v', hU, hqU, hv', he, hn⟩ := key _ hq
  rw [← hvg hq] at hn
  have hd : ContDiff ℝ ∞ fun p : Fin n → ℝ => ((t : ℝ), p) := contDiff_const.prodMk contDiff_id
  refine ⟨mem_univ _, congrArg Prod.fst hg, fun k => congrFun (congrArg Prod.snd hg) k,
    hn.congr fun τ hτ => fderiv_eq_of_eventuallyEq_convex (convex_permutohedron _) p.2 ?_ ?_ ?_ hτ⟩
  · exact ((hv'.contDiffAt (hU.mem_nhds hqU)).fst.comp (p : Fin n → ℝ)
      hd.contDiffAt).differentiableAt (by simp)
  · exact (hv.fst.comp hd).contDiffAt.differentiableAt (by simp)
  · have h₁ : Filter.Tendsto (fun p : Fin n → ℝ => ((t : ℝ), p)) (𝓝[permutohedron S] p)
        (𝓝[K] (t, p)) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hd.continuous.continuousAt.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun p' hp' => ⟨t.2, hp'⟩)
    filter_upwards [h₁.eventually he, eventually_mem_nhdsWithin] with p' h₂ hp'
    exact congrArg Prod.fst (h₂.trans (hvg ⟨t.2, hp'⟩).symm)

/-- A smooth family of framed neat immersions of the cube flow category over itself is a smooth
family of framed neat immersions of the cube flow category. -/
theorem IsSmoothFraming.isFramedFamily_id
    {H : unitInterval → FlowFraming (CubeFlowCategory.{u} n) (level b) d}
    (h : IsSmoothFraming (𝟭 (CubeFlowCategory.{u} n)) b H) :
    IsFramedFamily b (fun t => (H t).immersion) fun t => (H t).frame :=
  isFramedFamily (F := pointDiagram.{u} n) h

end StatementNotions
