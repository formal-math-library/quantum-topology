/-
Lemmas only: the boundary class on the two sides of a hyperbolic crossing.
-/
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.LimitGerm
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.RaisedGerm
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.RaisedLimit

/-!
# The boundary classes at the two sides of a hyperbolic crossing

Near the crossing the framed boundary of the curve has the class of the standard crossing of the
sign of `-g` (`SkeinsOnBranes.HyperbolicData.Reference.eventually_hasLink_curveAt`): in the
windows it is moved to the hills without a crossing change, and the moved boundaries converge.
-/

open Set Filter Topology Skein SkeinStructure.CrossingWindow Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

open Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}
  {d : HyperbolicData S γ t₀ c}

namespace HyperbolicData.Reference

/-- **The class on the two sides.**  On the side where `ζ g < 0` the framed boundary of the curve
near the crossing curve has the class of the crossing of sign `ζ`. -/
theorem eventually_hasLink_curveAt (R : d.Reference) (hγ : Continuous γ) {ζ μ : ℝ} (hμ : 0 < μ)
    (hle : μ * (radius + 2) ≤ R.wins.half)
    (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (crossingBand (d.chart t₀) R.wins R.width R.strip ζ μ)) :
    ∀ᶠ t in 𝓝[d.times \ {t₀}] t₀, ζ * d.param t < 0 → (S.curve (d.curveAt t)).IsEmbedded →
      ∀ L, (S.curve (d.curveAt t)).HasLink B (S.time (γ t)) L →
        L = OrientedLinkClass.mk _ hb := by
  have hR := six_le_radius
  have h8 : 8 * μ ≤ R.wins.half := le_trans (by nlinarith) hle
  obtain ⟨V, hV, hVper, hVξ⟩ := B.exists_vectorField_lift
  obtain ⟨f, hf, hfp, hfc, hlift⟩ := R.exists_raisedLift hγ ζ hμ (by linarith)
  set s₀ := S.time (γ t₀)
  set v : Fin R.count → ℝ → ℝ × ℂ := fun k θ => V (s₀, f k θ)
  have hv : ∀ k, ContDiff ℝ ∞ (v k) := fun k => hV.comp (contDiff_const.prodMk (hf k))
  have hvp : ∀ k θ, v k (θ + 1) = v k θ := fun k θ => by
    simp only [v]
    rw [← hVper s₀ (f k θ) _ (hfp k θ), add_sub_cancel]
  obtain ⟨hmod, hg₀, hcl⟩ := R.linkClass_crossingBand hμ (by linarith) hb hf hv hfc fun k θ =>
    congrArg (fun y : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) =>
      (y.2 : EuclideanSpace ℝ (Fin 1) × ℂ)) (hVξ s₀ (f k θ))
  obtain ⟨ε, hε, hnear⟩ := SolidTorus.exists_pos_forall_fieldLift_near hf hv hvp hmod
  -- the field on nearby lifts is near that on the limit
  have hfield : ∀ k, ∀ᶠ p : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × ℝ in R.nearby ×ˢ 𝓝[>] 0,
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x, dist x (f k θ) < p.2 →
        ‖V (S.time (γ p.1.1), x) - V (s₀, f k θ)‖ < ε := fun k => by
    refine eventually_forall_near_graph (P := fun (q : ℝ × (Fin R.count → ℝ → ℝ × ℂ)) θ x =>
      ‖V (S.time (γ q.1), x) - V (s₀, f k θ)‖ < ε) isCompact_Icc (hf k).continuous fun θ _ => ?_
    have h1 : Tendsto (fun q : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × ℝ × (ℝ × ℂ) =>
        (V (S.time (γ q.1.1), q.2.2) - V (s₀, f k q.2.1))) (R.nearby ×ˢ 𝓝 (θ, f k θ))
        (𝓝 (V (s₀, f k θ) - V (s₀, f k θ))) :=
      ((hV.continuous.tendsto _).comp (((R.tendsto_time hγ).comp tendsto_fst).prodMk_nhds
        ((continuous_snd.tendsto _).comp tendsto_snd))).sub
        (((hV.continuous.comp (continuous_const.prodMk ((hf k).continuous.comp continuous_fst))
          ).tendsto _).comp tendsto_snd)
    rw [sub_self] at h1
    simpa using h1.norm.eventually (Iio_mem_nhds (by simpa using hε))
  obtain ⟨pa, hpa, pb, hpb, hfield'⟩ := eventually_prod_iff.1 (eventually_all.2 hfield)
  obtain ⟨r, hr, hr0⟩ := (hpb.and self_mem_nhdsWithin).exists
  refine (R.exists_of_eventually_nearby hγ (P := fun t _ => ζ * d.param t < 0 →
      (S.curve (d.curveAt t)).IsEmbedded → ∀ L,
        (S.curve (d.curveAt t)).HasLink B (S.time (γ t)) L → L = OrientedLinkClass.mk _ hb) ?_).mono
    fun t ⟨_, ht⟩ => ht
  filter_upwards [hlift (min ε r) (lt_min hε hr0), R.eventually_isBandGerm hγ hV hVper hVξ, hpa,
    R.eventually_isBandGerm_raised hγ hμ (ζ := ζ) (by linarith) hV hVper hVξ] with q hF hg hq hraise
    hsign hemb L hL
  obtain ⟨F, hFs, hFp, hFc, hF0, hF1⟩ := hF
  set s := S.time (γ q.1)
  set G : ℝ → Fin R.count → ℝ → ℝ × ℂ := fun u k θ => V (s, F u k θ)
  have hsection : ∀ u k, ContDiff ℝ ∞ (F u k) := fun u k =>
    (hFs k).comp (contDiff_const.prodMk contDiff_id)
  have hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ))
      fun k p => SolidTorus.cover (SolidTorus.fieldLift (F u k) (G u k) p) := fun u _ =>
    hraise hsign hemb (Real.smoothTransition u)
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩ (F u) (hsection u) (hFp u)
      (hFc u)
  have hfam := linkClass_fieldLift_eq (F := F) (G := G) hFs
    (fun k => hV.comp (contDiff_const.prodMk (hFs k))) hgerm
  obtain ⟨-, hga, hlink⟩ := hg.2 hemb
  obtain ⟨w, hw, h₀, h₁, hEq⟩ := hnear (F 1) (G 1) (hsection 1)
    (fun k => hV.comp (contDiff_const.prodMk (hsection 1 k))) (hFp 1)
    (fun k θ => by
      simp only [G]
      rw [← hVper s (F 1 k θ) _ (hFp 1 k θ), add_sub_cancel])
    fun k θ hθ => by
      obtain ⟨e1, e2⟩ := hF1 k θ hθ
      refine ⟨e1.trans_le (min_le_left _ _), e2.trans_le (min_le_left _ _),
        hfield' hq hr k θ hθ _ ?_⟩
      rw [dist_eq_norm]
      exact e1.trans_le (min_le_right _ _)
  calc L = hga.linkClass := hlink L hL
    _ = (hgerm 0 (left_mem_Icc.2 zero_le_one)).linkClass :=
        IsBandGerm.linkClass_congr _ _ (by simp only [G, hF0])
    _ = (hgerm 1 (right_mem_Icc.2 zero_le_one)).linkClass := hfam
    _ = OrientedLinkClass.mk _ h₁ := IsBandGerm.linkClass_eq_mk_thinBand _ hw h₁
    _ = OrientedLinkClass.mk _ h₀ := hEq.symm
    _ = hg₀.linkClass := (hg₀.linkClass_eq_mk_thinBand hw h₀).symm
    _ = OrientedLinkClass.mk _ hb := hcl

end HyperbolicData.Reference

end SkeinsOnBranes

end
