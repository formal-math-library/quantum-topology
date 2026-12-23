/-
The tube of the cylinder over a set in a Euclidean space.
-/
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.Nearest
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The tube of a cylinder

For a closed set `K` of a Euclidean space `F` the cylinder `ℝ × K` in the orthogonal sum `ℝ × F`
has the distance, the nearest points and the cone term of `K`, read in the second coordinate.

## Main results

* `Manifold.ConeTube.IsRegularZeroSet.prod`: the cylinder is a regular zero set.
* `Manifold.ConeTube.IsTubePoint.prod`, `Manifold.ConeTube.HasTube.prod`: its tube.
* `Manifold.ConeTube.coneTerm_prod`: its cone term.
-/

open Metric Filter Set WithLp
open scoped ContDiff Topology InnerProductSpace

noncomputable section

namespace Manifold.ConeTube

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set F}
  {p : WithLp 2 (ℝ × F)} {ε : ℝ}

/-- The cylinder over a regular zero set is a regular zero set. -/
theorem IsRegularZeroSet.prod (h : IsRegularZeroSet K) :
    IsRegularZeroSet {p : WithLp 2 (ℝ × F) | p.snd ∈ K} := by
  intro p hp
  obtain ⟨U, G, hU, hpU, hG, hz, hs⟩ := h p.snd hp
  have hd := ((hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨WithLp.sndL 2 ℝ ℝ F ⁻¹' U, G ∘ WithLp.sndL 2 ℝ ℝ F,
    hU.preimage (WithLp.sndL 2 ℝ ℝ F).continuous, hpU,
    hG.comp (WithLp.sndL 2 ℝ ℝ F).contDiff.contDiffOn (mapsTo_preimage _ _),
    fun x hx => hz x.snd hx, fun c => ?_⟩
  obtain ⟨v, hv⟩ := hs c
  refine ⟨toLp 2 (0, v), ?_⟩
  have hcomp : HasFDerivAt (G ∘ ⇑(WithLp.sndL 2 ℝ ℝ F))
      ((fderiv ℝ G p.snd).comp (WithLp.sndL 2 ℝ ℝ F)) p :=
    hd.comp p (WithLp.sndL 2 ℝ ℝ F).hasFDerivAt
  rw [hcomp.fderiv]
  exact hv

variable [FiniteDimensional ℝ F]

/-- The distance to the cylinder is that to the set. -/
theorem infDist_prod (hc : IsClosed K) (p : WithLp 2 (ℝ × F)) :
    infDist p {q : WithLp 2 (ℝ × F) | q.snd ∈ K} = infDist p.snd K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨y, hy, hd⟩ := hc.exists_infDist_eq_dist hne p.snd
  have hsame : dist p (toLp 2 (p.fst, y)) = dist p.snd y := by
    rw [prod_dist_eq_of_L2]
    simp [Real.sqrt_sq dist_nonneg]
  refine le_antisymm ?_ ((le_infDist ⟨toLp 2 (p.fst, y), hy⟩).2 fun q hq => ?_)
  · rw [hd, ← hsame]
    exact infDist_le_dist_of_mem hy
  · refine (infDist_le_dist_of_mem (x := p.snd) (hq : q.snd ∈ K)).trans ?_
    rw [prod_dist_eq_of_L2]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- A nearest point of the cylinder is straight beside a nearest point of the set. -/
theorem dist_eq_infDist_prod_iff (hc : IsClosed K) {q : WithLp 2 (ℝ × F)} (hq : q.snd ∈ K) :
    dist p q = infDist p {q : WithLp 2 (ℝ × F) | q.snd ∈ K} ↔
      q.fst = p.fst ∧ dist p.snd q.snd = infDist p.snd K := by
  rw [infDist_prod hc, prod_dist_eq_of_L2]
  have hle := infDist_le_dist_of_mem (x := p.snd) hq
  have h0 : 0 ≤ infDist p.snd K := infDist_nonneg
  constructor
  · intro h
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) h0] at h
    have h1 : dist p.fst q.fst ^ 2 = 0 := by nlinarith [dist_nonneg (x := p.fst) (y := q.fst)]
    refine ⟨(dist_eq_zero.1 (sq_eq_zero_iff.1 h1)).symm, le_antisymm ?_ hle⟩
    nlinarith [dist_nonneg (x := p.snd) (y := q.snd)]
  · rintro ⟨h1, h2⟩
    rw [h1, dist_self, h2]
    simp [Real.sqrt_sq h0]

/-- A tube point of the set gives one of the cylinder, with the nearest point beside it. -/
theorem IsTubePoint.prod (h : IsTubePoint K p.snd) (hc : IsClosed K) (hne : K.Nonempty) :
    IsTubePoint {q : WithLp 2 (ℝ × F) | q.snd ∈ K} p ∧
      nearest {q : WithLp 2 (ℝ × F) | q.snd ∈ K} p = toLp 2 (p.fst, nearest K p.snd) := by
  have key : ∀ u : WithLp 2 (ℝ × F),
      (∀ z ∈ K, dist u.snd z = infDist u.snd K → z = nearest K u.snd) →
      nearest {q : WithLp 2 (ℝ × F) | q.snd ∈ K} u = toLp 2 (u.fst, nearest K u.snd) := by
    intro u hu
    have hs := nearest_spec hc hne u.snd
    have hq : (toLp 2 (u.fst, nearest K u.snd)).snd ∈ K := hs.1
    refine nearest_eq hq ((dist_eq_infDist_prod_iff hc hq).2 ⟨rfl, hs.2⟩) fun z hz e => ?_
    obtain ⟨e1, e2⟩ := (dist_eq_infDist_prod_iff hc hz).1 e
    exact WithLp.ofLp_injective 2 (Prod.ext e1 (hu _ hz e2))
  have hu : ∀ᶠ u in 𝓝 p, ∀ z ∈ K, dist u.snd z = infDist u.snd K → z = nearest K u.snd :=
    (WithLp.sndL 2 ℝ ℝ F).continuous.continuousAt.eventually (h.eventually_unique hc)
  refine ⟨⟨fun y hy y' hy' e e' => ?_, ?_⟩, key p hu.self_of_nhds⟩
  · obtain ⟨e1, e2⟩ := (dist_eq_infDist_prod_iff hc hy).1 e
    obtain ⟨e1', e2'⟩ := (dist_eq_infDist_prod_iff hc hy').1 e'
    exact WithLp.ofLp_injective 2 (Prod.ext (e1.trans e1'.symm) (h.1 _ hy _ hy' e2 e2'))
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (hu.mono key)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ F).symm.contDiff.contDiffAt.comp p
      ((WithLp.fstL 2 ℝ ℝ F).contDiff.contDiffAt.prodMk
        (h.2.comp p (WithLp.sndL 2 ℝ ℝ F).contDiff.contDiffAt))

/-- The tube of a set gives one of the cylinder over it. -/
theorem HasTube.prod (h : HasTube K ε) (hc : IsClosed K) (hne : K.Nonempty) :
    HasTube {q : WithLp 2 (ℝ × F) | q.snd ∈ K} ε :=
  ⟨h.1, fun p hp => ((h.2 p.snd (infDist_prod hc p ▸ hp)).prod hc hne).1⟩

/-- The normal projection of the cylinder is that of the set in the second coordinate. -/
theorem normalProj_prod (t : ℝ) {y : F} (hy : y ∈ K) (v : WithLp 2 (ℝ × F)) :
    normalProj {q : WithLp 2 (ℝ × F) | q.snd ∈ K} (toLp 2 (t, y)) v =
      toLp 2 (0, normalProj K y v.snd) := by
  set Z := {q : WithLp 2 (ℝ × F) | q.snd ∈ K}
  have hT : ∀ a : ℝ, ∀ b ∈ tangentSpan K y, toLp 2 (a, b) ∈ tangentSpan Z (toLp 2 (t, y)) := by
    intro a b hb
    have h0 : toLp 2 (a, (0 : F)) ∈ tangentSpan Z (toLp 2 (t, y)) := by
      refine Submodule.subset_span ⟨fun r => toLp 2 (t + r * a, y), by simp, ?_,
        .of_forall fun r => hy⟩
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ F).symm.hasFDerivAt.comp_hasDerivAt 0
        (((hasDerivAt_mul_const a).const_add t).prodMk (hasDerivAt_const (0 : ℝ) y))
    have h1 : toLp 2 ((0 : ℝ), b) ∈ tangentSpan Z (toLp 2 (t, y)) := by
      induction hb using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨γ, hγ0, hγ, hγK⟩ := hx
        refine Submodule.subset_span ⟨fun r => toLp 2 (t, γ r), by simp [hγ0], ?_, hγK⟩
        exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ F).symm.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_const (0 : ℝ) t).prodMk hγ)
      | zero => exact Submodule.zero_mem _
      | add x z _ _ hx hz =>
        convert Submodule.add_mem _ hx hz using 1
        rw [← WithLp.toLp_add]
        simp
      | smul c x _ hx =>
        convert Submodule.smul_mem _ c hx using 1
        rw [← WithLp.toLp_smul]
        simp
    convert Submodule.add_mem _ h0 h1 using 1
    rw [← WithLp.toLp_add]
    simp
  have hT' : tangentSpan Z (toLp 2 (t, y)) ≤
      (tangentSpan K y).comap ((WithLp.sndL 2 ℝ ℝ F).toLinearMap) := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨γ, hγ0, hγ, hγK⟩
    exact Submodule.subset_span ⟨fun r => (γ r).snd, by simp [hγ0],
      (WithLp.sndL 2 ℝ ℝ F).hasFDerivAt.comp_hasDerivAt 0 hγ, hγK⟩
  show (tangentSpan Z (toLp 2 (t, y)))ᗮ.starProjection v = toLp 2 (0, normalProj K y v.snd)
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    (K := (tangentSpan Z (toLp 2 (t, y)))ᗮ) ?_ ?_)
  · refine (Submodule.mem_orthogonal _ _).2 fun w hw => ?_
    rw [prod_inner_apply]
    simp only [inner_zero_right, zero_add]
    exact (Submodule.mem_orthogonal _ _).1
      ((tangentSpan K y)ᗮ.starProjection_apply_mem v.snd) _ (hT' hw)
  · refine Submodule.le_orthogonal_orthogonal _ ?_
    convert hT v.fst _ (show v.snd - normalProj K y v.snd ∈ tangentSpan K y from ?_) using 1
    · exact WithLp.ofLp_injective 2 (by ext <;> simp)
    · have := (tangentSpan K y)ᗮ.sub_starProjection_mem_orthogonal v.snd
      rwa [Submodule.orthogonal_orthogonal] at this

/-- The cone term of the cylinder is that of the set in the second coordinate. -/
theorem coneTerm_prod (h : HasTube K ε) (hc : IsClosed K) (p v w : WithLp 2 (ℝ × F)) :
    coneTerm {q : WithLp 2 (ℝ × F) | q.snd ∈ K} ε p v w = coneTerm K ε p.snd v.snd w.snd := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [coneTerm]
  by_cases hp : infDist p.snd K < ε
  · obtain ⟨-, hN⟩ := (h.2 p.snd hp).prod hc hne
    simp [coneTerm, infDist_prod hc, hN, normalProj_prod _ (nearest_spec hc hne p.snd).1,
      dotForm_apply]
  · rw [coneTerm_eq_zero h.1 (by linarith [h.1, infDist_prod hc p, not_lt.1 hp]),
      coneTerm_eq_zero h.1 (by linarith [h.1, not_lt.1 hp])]
    rfl

end Manifold.ConeTube
