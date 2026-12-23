/-
Paths of families of discs in a surface are made of smooth isotopies.
-/
import Canon.Lemmas.FurtherNotions.PlaneDiscs
import Canon.Lemmas.FurtherNotions.SmoothFamilies
import Canon.Lemmas.RibbonGraph.Surface.Pullback
import Canon.Published5.SkeinDiscs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.Topology.Subpath

/-!
# Paths of families of discs

A path of families of discs in a surface is homotopic to a composite of smooth isotopies and their
inverses.  For a short time, shrunk discs stay in one chart, where they can be moved along straight
lines.  So a functor on the fundamental groupoid is known from its values on smooth isotopies.

## Main definitions

* `Published5.SkeinDiscs.Test.shrunk`: families of discs that shrink towards points.
* `Published5.SkeinDiscs.Test.IsSmoothIsotopy`: smooth isotopies of families of discs.

## Main results

* `Published5.SkeinDiscs.Test.continuous_iff`: continuous families of families of discs.
* `Published5.SkeinDiscs.Test.exists_homotopic_smooth`: short paths are homotopic to smooth ones.
* `Published5.SkeinDiscs.Test.functor_ext`: functors on the fundamental groupoid that agree on
  smooth isotopies are equal.
-/

open Set Filter TopologicalSpace RibbonGraphB FurtherNotions SmoothFamilies Function
open scoped ContDiff Manifold Topology

noncomputable section

namespace Published5.SkeinDiscs.Test

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {r : ℕ} {U : Opens M}

/-- The discs of a family depend continuously on the family, with all their derivatives. -/
theorem continuousJets_map (i : Fin r) : ContinuousJets fun e : DiscFamily r U => e.map i := by
  refine .of_charts fun e p => ?_
  let c := chartAt (ℝ × ℝ) (e.map i p)
  have hp : e.map i p ∈ c.source := mem_chart_source _ _
  have hc : c ∈ atlas (ℝ × ℝ) M := chart_mem_atlas _ _
  have hcd : ∀ {e : DiscFamily r U} {p : ℝ × ℝ}, e.map i p ∈ c.source →
      ContDiffAt ℝ ∞ (c ∘ e.map i) p := fun {e p} hp =>
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) hp).comp p
      (e.contMDiff i p)).contDiffAt
  obtain ⟨K, hK, hKc, hK'⟩ := local_compact_nhds
    ((e.contMDiff i).continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp))
  have hS : ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ e' in 𝓝 e, MapsTo (e'.map i) K c.source ∧ ∀ p ∈ K,
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m (c ∘ e'.map i) p - iteratedFDeriv ℝ m (c ∘ e.map i) p‖ < ε :=
    fun n ε hε => IsOpen.mem_nhds (isOpen_generateFrom_of_mem ⟨e, i, c, hc, K, n, ε, hK', hKc, hε,
      rfl⟩) ⟨hKc, fun _ _ _ _ => by rwa [sub_self, norm_zero]⟩
  have hj : JetContinuousAt (fun e : DiscFamily r U => c ∘ e.map i) e p := fun n => by
    refine ⟨((hS 0 1 one_pos).prod_nhds hK).mono fun z hz => (hcd (hz.1.1 hz.2)).of_le
      (mod_cast le_top), Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    have h1 := Metric.tendsto_nhds.1 ((hcd hp).iteratedFDeriv_right (m := 0) (i := n)
      (mod_cast le_top)).continuousAt (ε / 2) (half_pos hε)
    filter_upwards [(hS n (ε / 2) (half_pos hε)).prod_nhds (h1.and hK)] with z hz
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add ((dist_eq_norm _ _).trans_lt
      (hz.1.2 z.2 hz.2.2 n le_rfl)) hz.2.1).trans_eq (add_halves ε))
  refine ⟨(ContinuousAt.comp (g := c.symm) (f := fun z : DiscFamily r U × (ℝ × ℝ) =>
    (c ∘ z.1.map i) z.2) (c.continuousAt_symm (c.map_source hp)) hj.continuousAt).congr ?_,
      c, hc, hp, hj⟩
  exact ((hS 0 1 one_pos).prod_nhds hK).mono fun z hz => c.left_inv (hz.1.1 hz.2)

/-- A family of families of discs is continuous exactly when the discs depend continuously on the
parameter, with all their derivatives. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {σ : X → DiscFamily r U} :
    Continuous σ ↔ ∀ i, ContinuousJets fun x => (σ x).map i := by
  refine ⟨fun h i => (continuousJets_map i).comp_left h, fun h => continuous_generateFrom_iff.2 ?_⟩
  rintro _ ⟨e, i, c, hc, K, n, ε, hK, he, -, rfl⟩
  exact (h i).isOpen_setOf_norm_sub_lt (.const (e.contMDiff i)) hc hK he n ε

end

/-! ### Shrinking the plane -/

/-- A coordinate at the time `t` of the shrinking of the line to the interval `(0, ρ)`. -/
def shrinkLine (ρ t x : ℝ) : ℝ :=
  (1 - t) * x + t * (ρ * Real.sigmoid x)

/-- It increases. -/
theorem exists_hasDerivAt_shrinkLine {ρ : ℝ} (hρ : 0 < ρ) (t : unitInterval) (x : ℝ) :
    ∃ d > 0, HasDerivAt (shrinkLine ρ t) d x := by
  refine ⟨_, ?_, ((hasDerivAt_id' x).const_mul (1 - (t : ℝ))).add
    (((Real.hasDerivAt_sigmoid x).const_mul ρ).const_mul (t : ℝ))⟩
  have h := mul_pos hρ (mul_pos (Real.sigmoid_pos x) (sub_pos.2 (Real.sigmoid_lt_one x)))
  obtain ht | ht := t.2.2.lt_or_eq
  · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg t.2.1 h.le)
  · rw [ht]
    linarith

/-- So it is injective. -/
theorem shrinkLine_injective {ρ : ℝ} (hρ : 0 < ρ) (t : unitInterval) :
    Injective (shrinkLine ρ t) :=
  (strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_shrinkLine hρ t x
    exact hd.trans_eq h.deriv.symm).injective

/-- The plane at the time `t` of its shrinking to the square `(0, ρ)²`. -/
def shrink (ρ t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (shrinkLine ρ t p.1, shrinkLine ρ t p.2)

/-- The plane shrinks smoothly. -/
theorem contDiff_shrink (ρ : ℝ) : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => shrink ρ z.1 z.2 := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => Real.sigmoid z.2.1 :=
    (contDiff_sigmoid.of_le le_top).comp contDiff_snd.fst
  have h2 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => Real.sigmoid z.2.2 :=
    (contDiff_sigmoid.of_le le_top).comp contDiff_snd.snd
  unfold shrink shrinkLine
  fun_prop

/-- It starts as the plane. -/
theorem shrink_zero (ρ : ℝ) : shrink ρ 0 = id := funext fun p => by simp [shrink, shrinkLine]

/-- It ends near the origin. -/
theorem shrink_one_mem {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ × ℝ) : shrink ρ 1 p ∈ Metric.ball 0 ρ := by
  have h : ∀ x, |shrinkLine ρ 1 x| < ρ := fun x => by
    have h1 := Real.sigmoid_pos x
    rw [shrinkLine, sub_self, zero_mul, zero_add, one_mul, abs_of_pos (mul_pos hρ h1)]
    nlinarith [Real.sigmoid_lt_one x]
  exact mem_ball_zero_iff.2 (max_lt (h p.1) (h p.2))

/-- It keeps its orientation. -/
theorem det_shrink_pos {ρ : ℝ} (hρ : 0 < ρ) (t : unitInterval) (p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (shrink ρ t) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_shrinkLine hρ t p.1
  obtain ⟨d', hd', h'⟩ := exists_hasDerivAt_shrinkLine hρ t p.2
  refine (mul_pos hd hd').trans_eq (Eq.symm ((PlaneDiscs.det_mfderiv
    ((h.comp_hasFDerivAt p hasFDerivAt_fst).prodMk
      (h'.comp_hasFDerivAt p hasFDerivAt_snd))).trans ?_))
  simp

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {r : ℕ} {U : Opens M}

/-- The discs `e` at the time `t` of their shrinking. -/
def shrunk {ρ : ℝ} (hρ : 0 < ρ) (t : unitInterval) (e : DiscFamily r U) : DiscFamily r U where
  map i := e.map i ∘ shrink ρ t
  mem i _ := e.mem i _
  contMDiff i := (e.contMDiff i).comp
    ((contDiff_shrink ρ).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  det_pos i p := (mul_pos (e.det_pos i _) (det_shrink_pos hρ t p)).trans_eq
    (det_mfderiv_comp ((e.contMDiff i).mdifferentiableAt (by simp))
      (((contDiff_shrink ρ).comp (contDiff_const.prodMk
        contDiff_id)).contMDiff.mdifferentiableAt (by simp))).symm
  injective i j p q h := by
    obtain ⟨h1, h2⟩ := e.injective i j _ _ h
    obtain ⟨h3, h4⟩ := Prod.mk.injEq _ _ _ _ ▸ h2
    exact ⟨h1, Prod.ext (shrinkLine_injective hρ t h3) (shrinkLine_injective hρ t h4)⟩

end

section Local

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {r : ℕ} {U : Opens M}

/-- The discs shrink continuously. -/
theorem continuous_shrunk {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous fun z : unitInterval × DiscFamily r U => shrunk hρ z.1 z.2 := by
  refine continuous_iff.2 fun i => ((continuousJets_map i).comp_left (u := Prod.snd)
    continuous_snd).comp (s := fun z : unitInterval × DiscFamily r U => shrink ρ z.1) fun z p => ?_
  exact JetContinuousAt.comp_left (f := fun t : ℝ => shrink ρ t)
    (u := fun z : unitInterval × DiscFamily r U => (z.1 : ℝ))
    (.of_contDiffAt (contDiff_shrink ρ).contDiffAt) (by fun_prop)

variable [IsOrientedAtlas M]

/-- Near a family of discs, the shrunk families of discs lie in charts, and there they form convex
sets. -/
theorem exists_convex_coordinates (e₀ : DiscFamily r U) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (c : Fin r → OpenPartialHomeomorph M (ℝ × ℝ))
      (S : Fin r → Set (ℝ × ℝ → ℝ × ℝ)), (∀ i, c i ∈ atlas (ℝ × ℝ) M) ∧ (∀ i, Convex ℝ (S i)) ∧
      (∀ h : Fin r → ℝ × ℝ → ℝ × ℝ, (∀ i, h i ∈ S i) → ∃ e : DiscFamily r U, ∀ i p,
        h i (shrink ρ 1 p) ∈ (c i).target ∧ e.map i p = (c i).symm (h i (shrink ρ 1 p))) ∧
      ∀ᶠ e in 𝓝 e₀, ∀ i, c i ∘ e.map i ∈ S i ∧ ∀ p, e.map i (shrink ρ 1 p) ∈ (c i).source := by
  let c := fun i => chartAt (ℝ × ℝ) (e₀.map i 0)
  have hc : ∀ i, c i ∈ atlas (ℝ × ℝ) M := fun i => chart_mem_atlas _ _
  have h0 : ∀ i, e₀.map i 0 ∈ (c i).source := fun i => mem_chart_source _ _
  have hA : ∀ i, 0 < (fderiv ℝ (c i ∘ e₀.map i) 0).det := fun i =>
    (PlaneDiscs.det_fderiv_chart_comp_pos_iff (hc i) ((e₀.contMDiff i).mdifferentiableAt (by simp))
      (h0 i)).2 (e₀.det_pos i 0)
  choose κ hκ hinj using fun i => PlaneDiscs.exists_pos_injOn_of_norm_fderiv_sub_lt (hA i)
  have hB : ∀ i, ∃ δ > 0, Metric.ball (c i (e₀.map i 0)) δ ⊆
      (c i).target ∩ (c i).symm ⁻¹' range (e₀.map i) := fun i =>
    Metric.isOpen_iff.1 ((c i).isOpen_inter_preimage_symm (isOpen_range_embedding (e₀.contMDiff i)
      (e₀.det_pos i))) _ ⟨(c i).map_source (h0 i), 0, ((c i).left_inv (h0 i)).symm⟩
  choose δ hδ hB using hB
  have hN : ∀ᶠ z : DiscFamily r U × (ℝ × ℝ) in 𝓝 (e₀, 0), ∀ i, z.1.map i z.2 ∈ (c i).source ∧
      c i (z.1.map i z.2) ∈ Metric.ball (c i (e₀.map i 0)) (δ i) ∧
        ‖fderiv ℝ (c i ∘ z.1.map i) z.2 - fderiv ℝ (c i ∘ e₀.map i) 0‖ < κ i :=
    eventually_all.2 fun i => by
      have hj := (continuousJets_map (U := U) i).2 (c i) (hc i) e₀ 0 (h0 i)
      exact ((continuousJets_map i).1.continuousAt.eventually ((c i).open_source.mem_nhds
        (h0 i))).and ((hj.continuousAt.eventually (Metric.ball_mem_nhds _ (hδ i))).and
          ((hj.continuousAt_fderiv.eventually (Metric.ball_mem_nhds _ (hκ i))).mono fun z hz =>
            mem_ball_iff_norm.1 hz))
  obtain ⟨N, hN, V, hV, hNV⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 hV
  let S : Fin r → Set (ℝ × ℝ → ℝ × ℝ) := fun i => {h | ∀ p ∈ Metric.ball (0 : ℝ × ℝ) ρ,
    ContDiffAt ℝ ∞ h p ∧ h p ∈ Metric.ball (c i (e₀.map i 0)) (δ i) ∧
      ‖fderiv ℝ h p - fderiv ℝ (c i ∘ e₀.map i) 0‖ < κ i}
  refine ⟨ρ, hρ, c, S, hc, fun i => ?_, fun h hh => ?_, ?_⟩
  · intro h hh h' hh' a b ha hb hab p hp
    obtain ⟨h1, h2, h3⟩ := hh p hp
    obtain ⟨h1', h2', h3'⟩ := hh' p hp
    refine ⟨(h1.const_smul a).add (h1'.const_smul b), convex_ball _ _ h2 h2' ha hb hab, ?_⟩
    have hd := h1.differentiableAt (by simp)
    have hd' := h1'.differentiableAt (by simp)
    rw [fderiv_add (hd.const_smul a) (hd'.const_smul b), fderiv_const_smul hd,
      fderiv_const_smul hd']
    exact mem_ball_iff_norm.1 (convex_ball _ _ (mem_ball_iff_norm.2 h3) (mem_ball_iff_norm.2 h3') ha
      hb hab)
  · have hs := shrink_one_mem hρ
    have hi := fun i => hinj i (h i) _ (convex_ball 0 ρ) (fun p hp =>
      (hh i p hp).1.differentiableAt (by simp)) fun p hp => (hh i p hp).2.2
    have ht : ∀ i p, h i (shrink ρ 1 p) ∈ (c i).target := fun i p =>
      (hB i (hh i _ (hs p)).2.1).1
    have hr : ∀ i p, (c i).symm (h i (shrink ρ 1 p)) ∈ range (e₀.map i) := fun i p =>
      (hB i (hh i _ (hs p)).2.1).2
    have hsm : ContDiff ℝ ∞ (shrink ρ 1) :=
      (contDiff_shrink ρ).comp (contDiff_const.prodMk contDiff_id)
    have hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p => (c i).symm (h i (shrink ρ 1 p)) :=
      fun i p => (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (hc i))
        (ht i p)).comp p ((hh i _ (hs p)).1.comp p hsm.contDiffAt).contMDiffAt
    refine ⟨⟨fun i p => (c i).symm (h i (shrink ρ 1 p)), fun i p => ?_, hf, fun i p => ?_,
      fun i j p q hpq => ?_⟩, fun i p => ⟨ht i p, rfl⟩⟩
    · obtain ⟨q, hq⟩ := hr i p
      exact hq ▸ e₀.mem i q
    · refine (PlaneDiscs.det_fderiv_chart_comp_pos_iff (hc i) ((hf i).mdifferentiableAt (by simp))
        ((c i).map_target (ht i p))).1 ?_
      have h1 : (c i ∘ fun p => (c i).symm (h i (shrink ρ 1 p))) = h i ∘ shrink ρ 1 :=
        funext fun p => (c i).right_inv (ht i p)
      have h2 : 0 < (fderiv ℝ (shrink ρ 1) p).det :=
        (det_shrink_pos hρ 1 p).trans_eq (congrArg ContinuousLinearMap.det mfderiv_eq_fderiv)
      rw [h1, fderiv_comp p ((hh i _ (hs p)).1.differentiableAt (by simp))
        (hsm.differentiable (by simp) p)]
      exact (mul_pos ((hi i).2 _ (hs p)) h2).trans_eq (LinearMap.det_comp _ _).symm
    · obtain ⟨x, hx⟩ := hr i p
      obtain ⟨y, hy⟩ := hr j q
      obtain rfl := (e₀.injective i j x y (hx.trans (hpq.trans hy.symm))).1
      have h1 := (hi i).1 (hs p) (hs q) ((c i).symm.injOn (ht i p) (ht i q) hpq)
      obtain ⟨h2, h3⟩ := Prod.mk.injEq _ _ _ _ ▸ h1
      exact ⟨rfl, Prod.ext (shrinkLine_injective hρ 1 h2) (shrinkLine_injective hρ 1 h3)⟩
  · filter_upwards [hN] with e he i
    refine ⟨fun p hp => ⟨?_, (hNV (mk_mem_prod he (hρV hp)) i).2⟩, fun p =>
      (hNV (mk_mem_prod he (hρV (shrink_one_mem hρ p))) i).1⟩
    exact ((contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (hc i))
      (hNV (mk_mem_prod he (hρV hp)) i).1).comp p (e.contMDiff i p)).contDiffAt

end Local

section Motion

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {r : ℕ} {U : Opens M}

/-- The path `γ` is a smooth isotopy. -/
def IsSmoothIsotopy {e e' : DiscFamily r U} (γ : Path e e') : Prop :=
  ∃ σ : ℝ → Fin r → ℝ × ℝ → M, (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
    fun z : ℝ × (ℝ × ℝ) => σ z.1 i z.2) ∧ ∀ t : unitInterval, (γ t).map = σ t

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- Families with the same discs are equal. -/
theorem ext_map {e e' : DiscFamily r U} (h : e.map = e'.map) : e = e' := by
  cases e
  exact DiscFamily.mk.congr_simp _ _ h _ _ _ _

/-- Shrunk families of discs depend continuously on a parameter if they do so in charts. -/
theorem continuous_of_coordinates {X : Type*} [TopologicalSpace X] {W : X → DiscFamily r U} {ρ : ℝ}
    {c : Fin r → OpenPartialHomeomorph M (ℝ × ℝ)} (hc : ∀ i, c i ∈ atlas (ℝ × ℝ) M)
    {h : X → Fin r → ℝ × ℝ → ℝ × ℝ} (hW : ∀ x i p, h x i (shrink ρ 1 p) ∈ (c i).target ∧
      (W x).map i p = (c i).symm (h x i (shrink ρ 1 p)))
    (hh : ∀ x i p, JetContinuousAt (fun x => h x i) x (shrink ρ 1 p)) : Continuous W := by
  refine continuous_iff.2 fun i => .of_charts fun x p => ?_
  have h1 : JetContinuousAt (fun x => h x i ∘ shrink ρ 1) x p :=
    (hh x i p).comp (JetContinuousAt.comp_left (f := fun t : ℝ => shrink ρ t) (u := fun _ : X => 1)
      (.of_contDiffAt (contDiff_shrink ρ).contDiffAt) continuousAt_const)
  have h2 : (fun z : X × (ℝ × ℝ) => (W z.1).map i z.2) =
      fun z => (c i).symm ((h z.1 i ∘ shrink ρ 1) z.2) := funext fun z => (hW z.1 i z.2).2
  refine ⟨h2 ▸ ContinuousAt.comp (g := (c i).symm) (f := fun z : X × (ℝ × ℝ) =>
    (h z.1 i ∘ shrink ρ 1) z.2) ((c i).continuousAt_symm (hW x i p).1) h1.continuousAt,
      c i, hc i, ?_, h1.congr (Eventually.of_forall fun z => ?_)⟩
  · rw [(hW x i p).2]
    exact (c i).map_target (hW x i p).1
  · exact ((congrArg (c i) (hW z.1 i z.2).2).trans ((c i).right_inv (hW z.1 i z.2).1)).symm

variable [IsOrientedAtlas M]

/-- A short path of families of discs becomes homotopic to a smooth isotopy when its ends are shrunk
by smooth isotopies. -/
theorem exists_homotopic_smooth (e₀ : DiscFamily r U) : ∃ N ∈ 𝓝 e₀, ∀ {e e' : DiscFamily r U}
    (γ : Path e e'), (∀ t, γ t ∈ N) → ∃ (d d' : DiscFamily r U) (α : Path e d) (α' : Path e' d')
      (β : Path d d'), IsSmoothIsotopy α ∧ IsSmoothIsotopy α' ∧ IsSmoothIsotopy β ∧
        (γ.trans α').Homotopic (α.trans β) := by
  obtain ⟨ρ, hρ, c, S, hc, hS, hD, hN⟩ := exists_convex_coordinates e₀
  refine ⟨_, hN, fun {e e'} γ hγ => ?_⟩
  let F : (ContinuousMap.id (DiscFamily r U)).Homotopy
      ⟨shrunk hρ 1, (continuous_shrunk hρ).comp (Continuous.prodMk_right 1)⟩ :=
    ⟨⟨fun z => shrunk hρ z.1 z.2, continuous_shrunk hρ⟩, fun e => ext_map (funext fun i =>
      (congrArg (e.map i ∘ ·) (shrink_zero ρ)).trans rfl), fun e => rfl⟩
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun z : ℝ × (ℝ × ℝ) => shrink ρ z.1 z.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_shrink ρ).contMDiff
  have hF : ∀ e : DiscFamily r U, IsSmoothIsotopy (F.evalAt e) := fun e =>
    ⟨fun t i => e.map i ∘ shrink ρ t, fun i => (e.contMDiff i).comp hsm, fun t => rfl⟩
  have he := γ.source ▸ hγ 0
  have he' := γ.target ▸ hγ 1
  -- the linear motion, in coordinates
  let τ := Real.smoothTransition
  let l : ℝ → Fin r → ℝ × ℝ → ℝ × ℝ := fun t i =>
    (1 - τ t) • (c i ∘ e.map i) + τ t • (c i ∘ e'.map i)
  have hl : ∀ t i, l t i ∈ S i := fun t i => hS i (he i).1 (he' i).1
    (sub_nonneg.2 (Real.smoothTransition.le_one t)) (Real.smoothTransition.nonneg t) (by ring)
  let h : unitInterval × unitInterval → Fin r → ℝ × ℝ → ℝ × ℝ := fun z i =>
    (1 - (z.1 : ℝ)) • (c i ∘ (γ z.2).map i) + (z.1 : ℝ) • l z.2 i
  have hh : ∀ z i, h z i ∈ S i := fun z i => hS i (hγ z.2 i).1 (hl z.2 i)
    (sub_nonneg.2 z.1.2.2) z.1.2.1 (by ring)
  choose B hB using fun t => hD (l t) (hl t)
  choose W hW using fun z => hD (h z) (hh z)
  have hj : ∀ {f : DiscFamily r U} (_ : ∀ i, c i ∘ f.map i ∈ S i ∧
      ∀ p, f.map i (shrink ρ 1 p) ∈ (c i).source) i p,
        JetContinuousAt (fun f : DiscFamily r U => c i ∘ f.map i) f (shrink ρ 1 p) :=
    fun hf i p => (continuousJets_map i).2 (c i) (hc i) _ _ ((hf i).2 p)
  have hlj : ∀ t i p, JetContinuousAt (fun t => l t i) t (shrink ρ 1 p) := fun t i p =>
    ((hj he i p).comp_left (u := fun _ => e) continuousAt_const).smul_add_smul
      ((hj he' i p).comp_left (u := fun _ => e') continuousAt_const)
        (continuousAt_const.sub Real.smoothTransition.continuousAt)
          Real.smoothTransition.continuousAt
  have hBc : Continuous B := continuous_of_coordinates hc hB hlj
  have hWc : Continuous W := continuous_of_coordinates hc hW fun z i p =>
    ((hj (hγ z.2) i p).comp_left (u := fun z : unitInterval × unitInterval => γ z.2)
      (by fun_prop)).smul_add_smul ((hlj z.2 i p).comp_left
        (u := fun z : unitInterval × unitInterval => (z.2 : ℝ)) (by fun_prop))
          (by fun_prop) (by fun_prop)
  have hu : ∀ {f g : DiscFamily r U} (_ : ∀ i, c i ∘ f.map i ∈ S i ∧
      ∀ p, f.map i (shrink ρ 1 p) ∈ (c i).source) {k : Fin r → ℝ × ℝ → ℝ × ℝ}
      (_ : ∀ i p, k i (shrink ρ 1 p) ∈ (c i).target ∧ g.map i p = (c i).symm (k i (shrink ρ 1 p)))
      (_ : ∀ i, k i = c i ∘ f.map i), g = shrunk hρ 1 f := fun hf k hg hk =>
    ext_map (funext fun i => funext fun p => (hg i p).2.trans
      ((congrArg (c i).symm (congrFun (hk i) _)).trans ((c i).left_inv ((hf i).2 p))))
  have hl0 : ∀ i, l 0 i = c i ∘ e.map i := fun i => by simp [l, τ]
  have hl1 : ∀ i, l 1 i = c i ∘ e'.map i := fun i => by simp [l, τ]
  let β : Path (shrunk hρ 1 e) (shrunk hρ 1 e') :=
    ⟨⟨fun t => B t, hBc.comp continuous_subtype_val⟩, hu he (hB 0) hl0, hu he' (hB 1) hl1⟩
  have hβ : IsSmoothIsotopy β := by
    refine ⟨fun t => (B t).map, fun i => ?_, fun t => rfl⟩
    have h1 : ∀ {f : DiscFamily r U} (_ : ∀ i, c i ∘ f.map i ∈ S i ∧
        ∀ p, f.map i (shrink ρ 1 p) ∈ (c i).source),
          ContDiff ℝ ∞ fun p => c i (f.map i (shrink ρ 1 p)) := fun {f} hf =>
      contDiff_iff_contDiffAt.2 fun p => ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (hc i)) ((hf i).2 p)).comp p (((f.contMDiff i).comp
          (hsm.comp (contMDiff_const.prodMk contMDiff_id))) p)).contDiffAt
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        fun z : ℝ × (ℝ × ℝ) => l z.1 i (shrink ρ 1 z.2) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
        ((h1 he).comp contDiff_snd)).add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
          ((h1 he').comp contDiff_snd))).contMDiff
    intro z
    refine ((contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (hc i))
      (hB z.1 i z.2).1).comp z (h2 z)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    exact (hB z.1 i z.2).2
  have hγβ : (γ.map (continuous_shrunk hρ |>.comp (Continuous.prodMk_right 1))).Homotopic β := by
    refine ⟨⟨⟨⟨W, hWc⟩, fun t => ?_, fun t => ?_⟩, fun w t ht => ?_⟩⟩
    · exact hu (hγ t) (hW (0, t)) fun i => by simp [h]
    · exact ext_map (funext fun i => funext fun p => (hW (1, t) i p).2.trans
        ((congrArg (fun k : ℝ × ℝ → ℝ × ℝ => (c i).symm (k _)) (by simp [h])).trans
          (hB t i p).2.symm))
    · obtain rfl | rfl := ht
      · refine (hu he (hW (w, 0)) fun i => ?_).trans (congrArg (shrunk hρ 1) γ.source.symm)
        simp only [h, γ.source, Icc.coe_zero, hl0, ← add_smul, sub_add_cancel, one_smul]
      · refine (hu he' (hW (w, 1)) fun i => ?_).trans (congrArg (shrunk hρ 1) γ.target.symm)
        simp only [h, γ.target, Icc.coe_one, hl1, ← add_smul, sub_add_cancel, one_smul]
  refine ⟨_, _, F.evalAt e, F.evalAt e', β, hF e, hF e', hβ, ?_⟩
  exact (Path.Homotopic.map_trans_evalAt F γ).trans (.hcomp (.refl _) hγβ)

end Motion

section Induction

open CategoryTheory

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {r : ℕ} {U : Opens M}

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- The inverse of a smooth isotopy. -/
theorem IsSmoothIsotopy.symm {e e' : DiscFamily r U} {γ : Path e e'} (h : IsSmoothIsotopy γ) :
    IsSmoothIsotopy γ.symm := by
  obtain ⟨f, hf, hγ⟩ := h
  exact ⟨fun t => f (1 - t), fun i => ContMDiff.comp (g := fun z : ℝ × (ℝ × ℝ) => f z.1 i z.2)
    (f := fun z : ℝ × (ℝ × ℝ) => (1 - z.1, z.2)) (hf i) (((contDiff_const.sub
      contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
        fun t => hγ (unitInterval.symm t)⟩

variable [IsOrientedAtlas M]

/-- What holds of smooth isotopies and of composites holds of all homotopy classes of paths. -/
theorem morphismProperty_of_isSmoothIsotopy
    {P : MorphismProperty (FundamentalGroupoid (DiscFamily r U))} [P.IsStableUnderComposition]
    (h : ∀ {e e' : DiscFamily r U} (γ : Path e e'), IsSmoothIsotopy γ →
      P (FundamentalGroupoid.fromPath (.mk γ))) {x y : FundamentalGroupoid (DiscFamily r U)}
    (f : x ⟶ y) : P f := by
  have hloc : ∀ e₀ : DiscFamily r U, ∃ N ∈ 𝓝 e₀, ∀ {e e' : DiscFamily r U} (γ : Path e e'),
      (∀ t, γ t ∈ N) → P (FundamentalGroupoid.fromPath (.mk γ)) := fun e₀ => by
    obtain ⟨N, hN, hγ⟩ := exists_homotopic_smooth e₀
    refine ⟨N, hN, fun {e e'} γ hγN => ?_⟩
    obtain ⟨d, d', α, α', β, hα, hα', hβ, hh⟩ := hγ γ hγN
    have h1 : FundamentalGroupoid.fromPath (.mk γ) ≫ FundamentalGroupoid.fromPath (.mk α') =
        FundamentalGroupoid.fromPath (.mk α) ≫ FundamentalGroupoid.fromPath (.mk β) :=
      (FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).2 hh
    rw [(IsIso.eq_comp_inv _).2 h1, ← Groupoid.inv_eq_inv]
    exact P.comp_mem _ _ (P.comp_mem _ _ (h α hα) (h β hβ)) (h α'.symm hα'.symm)
  choose N hN hP using hloc
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective f
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun s => γ ⁻¹' interior (N (γ s))) (fun s => isOpen_interior.preimage γ.continuous)
    fun s _ => mem_iUnion.2 ⟨s, mem_interior_iff_mem_nhds.2 (hN _)⟩
  have key : ∀ n, P (FundamentalGroupoid.fromPath (.mk (γ.subpath 0 (t n)))) := fun n => by
    induction n with
    | zero =>
      rw [ht0, Path.subpath_self]
      exact hP (γ 0) _ fun _ => mem_of_mem_nhds (hN _)
    | succ n ih =>
      obtain ⟨s, hs⟩ := ht n
      have h1 : FundamentalGroupoid.fromPath (.mk (γ.subpath 0 (t n))) ≫
          FundamentalGroupoid.fromPath (.mk (γ.subpath (t n) (t (n + 1)))) =
            FundamentalGroupoid.fromPath (.mk (γ.subpath 0 (t (n + 1)))) :=
        (FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).2 ⟨.subpathTransSubpath γ _ _ _⟩
      rw [← h1]
      refine P.comp_mem _ _ ih (hP (γ s) _ fun u => interior_subset ?_)
      obtain ⟨v, hv, h2⟩ := (Path.range_subpath_of_le γ _ _ (htm n.le_succ)).subset ⟨u, rfl⟩
      exact h2 ▸ hs hv
  have hcast : ∀ {a b a' b' : DiscFamily r U} (γ : Path a b) (ha : a' = a) (hb : b' = b),
      P (FundamentalGroupoid.fromPath (.mk (γ.cast ha hb))) →
        P (FundamentalGroupoid.fromPath (.mk γ)) := by
    rintro a b _ _ γ rfl rfl h
    exact h
  have h1 := key n
  rw [hn n le_rfl, Path.subpath_zero_one] at h1
  exact hcast γ _ _ h1

end Induction

section Unique

open CategoryTheory

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {r : ℕ} {U : Opens M} {D : Type*} [Category D]

/-- Functors on the fundamental groupoid of the families of discs that agree on families and smooth
isotopies are equal. -/
theorem functor_ext {Φ Φ' : FundamentalGroupoid (DiscFamily r U) ⥤ D}
    (hobj : ∀ e, Φ.obj e = Φ'.obj e) (hmap : ∀ {e e' : DiscFamily r U} (γ : Path e e'),
      IsSmoothIsotopy γ → HEq (Φ.map (FundamentalGroupoid.fromPath (.mk γ)))
        (Φ'.map (FundamentalGroupoid.fromPath (.mk γ)))) : Φ = Φ' := by
  let P : MorphismProperty (FundamentalGroupoid (DiscFamily r U)) := fun _ _ f =>
    HEq (Φ.map f) (Φ'.map f)
  have : P.IsStableUnderComposition := ⟨fun _ _ hf hg =>
    Functor.map_comp_heq (hobj _) (hobj _) (hobj _) hf hg⟩
  exact Functor.hext hobj fun _ _ f => morphismProperty_of_isSmoothIsotopy (P := P) hmap f

end Unique

end Published5.SkeinDiscs.Test
