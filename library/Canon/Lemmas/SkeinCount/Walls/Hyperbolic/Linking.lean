/-
Lemmas only: the linking numbers of the curves near a hyperbolic crossing.
-/
import Canon.Lemmas.SkeinCount.Adapted.Family
import Canon.Lemmas.SkeinCount.Adapted.ModelHits
import Canon.Lemmas.SkeinCount.Stability.Crossing
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Data

/-!
# The linking numbers at a hyperbolic crossing

Off the double point the curves near the crossing curve and near its nodal curve have one count
of hits with the four-chain, and near it neither the branches nor the smoothing have a hit.  So
all these curves have one linking number
(`SkeinsOnBranes.HyperbolicData.exists_eventually_chainNumber`).
-/

open Set Filter Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

namespace HyperbolicData

variable (d : HyperbolicData S γ t₀ c)

/-- The two branches have one image at the origin. -/
theorem toFun_branch_zero_true :
    (S.curve c).toFun (d.branch true 0) = (S.curve c).toFun (d.branch false 0) :=
  (d.eq_iff _ _).2 (Or.inr Sym2.eq_swap)

variable [T2Space X]

/-- **The linking numbers at a hyperbolic crossing.**  At nearby times the curve near `c` and the
smoothed curve have, where transverse, one linking number. -/
theorem exists_eventually_chainNumber (hdim : finrank ℝ E = 6) (hγ : Continuous γ) :
    ∃ k : ℤ, ∀ᶠ t in 𝓝[d.times] t₀,
      ((S.curve (d.curveAt t)).IsTransverse B (S.time (γ t)) →
        (S.curve (d.curveAt t)).chainNumber B (S.time (γ t)) = k) ∧
      (0 < d.smoothParam t → (S.curve (d.smoothAt t)).IsTransverse B (S.time (γ t)) →
        (S.curve (d.smoothAt t)).chainNumber B (S.time (γ t)) = k) := by
  classical
  set τ : ℝ → ℝ := fun t => S.time (γ t) with hτ
  have hτc : Continuous τ := S.continuous_time.comp hγ
  have hc : c ∈ S.moduli (γ t₀) := d.curveAt_zero ▸ (d.curveAt_mem d.mem_times).2
  have hcv : d.nodal ∈ S.moduli (γ t₀) := (d.inter_nodal_zero.ge rfl).2
  set x₀ := (S.curve c).toFun (d.branch false 0)
  have hx₀ : x₀ ∈ d.dom t₀ := d.isModelParam.toFun_mem (le_of_eq Complex.zero_im.symm)
  obtain ⟨R, hR, hRev⟩ :=
    ChartFamily.eventually_mem d.isOpen_region d.mem_dom_iff d.mem_times hx₀
  obtain ⟨O, k, -, -, hOR, hnear, hnearNodal⟩ := S.exists_open_eventually_chainHits hdim hc hcv
    d.nodes_eq (N := {s(d.branch false 0, d.branch true 0)}) d.isomorphic (x₀ := x₀)
    (fun p q hpq => by
      rcases Sym2.eq_iff.1 (Finset.mem_singleton.1 hpq) with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rfl
      · exact d.toFun_branch_zero_true)
    d.isTransverse (fun p hp => hp.elim) hR
  -- in `O` the curve meets the chain nowhere
  have hlk : ∀ (t : ℝ) (v : S.Point), t ∈ d.times → (∀ x ∈ R, x ∈ d.dom t) →
      v ∈ S.moduli (γ t) → (S.curve v).IsTransverse B (τ t) →
      (∀ p ∈ (𝓡∂ 2).interior (S.curve v).carrier, (S.curve v).toFun p ∈ d.dom t →
        ∀ w, (S.curve v).toFun p ≠ B.chainMap (τ t) w) →
      (S.curve v).chainHits B (S.curve v).toFun (τ t) univ O = k →
      (S.curve v).chainNumber B (τ t) = k := by
    intro t v ht hRt hv htr hne hk
    rw [(S.curve v).chainNumber_eq_chainHits_add_mem B O
      (htr.finite_hits (S.curve v) B hdim (S.isHolomorphicAlongBoundary _ _ hv) (S.isTamed _)
        (S.isCompatible _)), hk, finsum_mem_eq_zero_of_forall_eq_zero, add_zero]
    intro x hx
    rw [intersectionSign_of_ne (hne x.1 hx.1 (hRt _ (hOR (subset_closure hx.2))) x.2), mul_zero]
  refine ⟨k, ?_⟩
  have hτt : Tendsto τ (𝓝[d.times] t₀) (𝓝 (τ t₀)) := hτc.continuousWithinAt.tendsto
  have hsmooth : ∀ᶠ t in 𝓝[d.times] t₀, 0 < d.smoothParam t →
      (MapsTo (S.curve (d.smoothAt t)).toFun
          ((𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier) (range (B.map (τ t))) →
        (S.curve (d.smoothAt t)).chainHits B (S.curve (d.smoothAt t)).toFun (τ t) univ O = k) := by
    have := ((hτt.mono_left (nhdsWithin_mono t₀ fun t ht => ht.1)).prodMk_nhds
      d.tendsto_smoothAt).eventually hnearNodal
    rw [eventually_nhdsWithin_iff] at this ⊢
    filter_upwards [this] with t ht htT hg using ht ⟨htT, hg⟩
  filter_upwards [hRev, (hτt.prodMk_nhds d.tendsto_curveAt).eventually hnear, hsmooth]
    with t ⟨htT, hRt⟩ hoff hoff'
  refine ⟨fun htr => ?_, fun hg htr => ?_⟩
  · exact hlk t _ htT hRt (d.curveAt_mem htT).2 htr
      (NodalMap.ne_chainMap_of_model (d.isAdaptedChart t htT) htr (d.isModelPiece t htT)
        fun i z _ _ _ => by cases i <;> simp [hyperbolicBranches]) (hoff htr.1)
  · exact hlk t _ htT hRt (d.smoothAt_mem htT hg).2 htr
      (NodalMap.ne_chainMap_of_model (d.isAdaptedChart t htT) htr (d.isModelPiece_smooth t htT hg)
        fun i z _ _ _ => by simp [hyperbolicSmoothing]) (hoff' hg htr.1)

end HyperbolicData

end SkeinsOnBranes

end
