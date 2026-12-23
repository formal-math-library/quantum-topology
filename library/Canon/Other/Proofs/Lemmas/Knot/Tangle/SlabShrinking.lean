import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabIsotopy
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Compression

/-!
# Straightening and shrinking charts of the slab

A supported diffeotopy makes a chart of the slab a straight box near the origin, and a model with
a horizontal cone as its tail is shrunk inside its chart, with the same rays left outside for all
models with this tail.

## Main results

* `Canon.IsSlabChart.exists_straight`, `Canon.IsSlabChart.exists_shrunk`
-/

noncomputable section

open scoped ContDiff Manifold
open Set Filter Function Metric Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

open Skein (modelBox vertical)
open Skein.SpaceBracket (HasTail shrink shrunkPoint shrunkRays)

variable {φ : E → E}

/-- The straight box without its centre and scale. -/
def slabBoxLinear : E →L[ℝ] E :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight !₂[(1 : ℝ), 0, 0] +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight !₂[(0 : ℝ), 0, 1] +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight !₂[(0 : ℝ), -1, 0]

lemma slabBoxPoint_eq (p : E) (ε : ℝ) (q : E) : slabBoxPoint p ε q = p + ε • slabBoxLinear q := by
  ext j; fin_cases j <;> simp [slabBoxLinear, sub_eq_add_neg]

/-- The straight box keeps the orientation. -/
lemma det_slabBoxLinear : LinearMap.det slabBoxLinear.toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, slabBoxLinear]

/-- The box of the models lies in the ball of radius seven quarters. -/
lemma modelBox_subset_closedBall : modelBox ⊆ closedBall (0 : E) (7 / 4) := fun q hq => by
  have h0 := (sq_lt_one_iff_abs_lt_one (q 0)).2 (hq 0)
  have h1 := (sq_lt_one_iff_abs_lt_one (q 1)).2 (hq 1)
  have h2 := (sq_lt_one_iff_abs_lt_one (q 2)).2 (hq 2)
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg q, Skein.FrameParity.sq_norm_eq q]

namespace IsSlabChart

/-- A chart scaled at its origin is a chart. -/
lemma comp_smul (h : IsSlabChart φ) {c : ℝ} (hc : 0 < c) : IsSlabChart fun q => φ (c • q) := by
  refine ⟨h.isOpenEmbedding.comp (Homeomorph.smulOfNeZero c hc.ne').isOpenEmbedding,
    h.contDiff.comp (contDiff_id.const_smul c), fun q => ?_, fun q => h.mem_slab _⟩
  rw [show fderiv ℝ (fun x => φ (c • x)) q =
      (fderiv ℝ φ (c • q)).comp (c • ContinuousLinearMap.id ℝ E) from
    ((h.contDiff.differentiable (by simp) _).hasFDerivAt.comp q
      ((hasFDerivAt_id q).const_smul c)).fderiv, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  refine mul_pos (h.det_pos _) ?_
  rw [show (c • ContinuousLinearMap.id ℝ E).toLinearMap = c • LinearMap.id from rfl,
    LinearMap.det_smul, LinearMap.det_id]
  positivity

/-- A supported diffeotopy makes a chart a straight box at the image of the origin on a ball. -/
theorem exists_straight (h : IsSlabChart φ) :
    ∃ (δ : ℝ) (G : E → E), 0 < δ ∧ IsSupportedDiffeotopic G ∧
      EqOn (φ ∘ G) (slabBoxPoint (φ 0) δ) (closedBall 0 2) := by
  set U : Set E := (fun q => φ 0 + slabBoxLinear q) ⁻¹' range φ
  set f : E → E := fun q => invFun φ (φ 0 + slabBoxLinear q)
  have hU : IsOpen U := h.isOpenEmbedding.isOpen_range.preimage
    (continuous_const.add slabBoxLinear.continuous)
  have h0U : (0 : E) ∈ U := ⟨0, by simp⟩
  have hinv : ∀ q, ContDiffAt ℝ ∞ (invFun φ) (φ q) := fun q =>
    contMDiffAt_iff_contDiffAt.1 (contMDiffAt_invFun (contMDiff_iff_contDiff.2 h.contDiff)
      h.isOpenEmbedding (q := q) (by rw [mfderiv_eq_fderiv]; exact h.bijective_fderiv q))
  have hf : ContDiffOn ℝ ∞ f U := fun q hq => by
    obtain ⟨y, hy⟩ := hq
    exact ((hy ▸ hinv y).comp q
      (contDiff_const.add slabBoxLinear.contDiff).contDiffAt).contDiffWithinAt
  have hφf : ∀ q ∈ U, φ (f q) = φ 0 + slabBoxLinear q := fun q hq => invFun_eq hq
  have hf0 : f 0 = 0 := by
    simp only [f, map_zero, add_zero]
    exact leftInverse_invFun h.isOpenEmbedding.injective 0
  have hdet : 0 < LinearMap.det (fderiv ℝ f 0).toLinearMap := by
    have hd : HasFDerivAt (φ ∘ f) ((fderiv ℝ φ (f 0)).comp (fderiv ℝ f 0)) 0 :=
      (h.contDiff.differentiable (by simp) _).hasFDerivAt.comp 0
        ((hf.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
    have hL : HasFDerivAt (φ ∘ f) slabBoxLinear 0 :=
      (slabBoxLinear.hasFDerivAt.const_add (φ 0)).congr_of_eventuallyEq
        (eventually_of_mem (hU.mem_nhds h0U) fun q hq => hφf q hq)
    have he := congrArg (fun T : E →L[ℝ] E => LinearMap.det T.toLinearMap) (hd.unique hL)
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_slabBoxLinear] at he
    refine (pos_iff_pos_of_mul_pos ?_).1 (h.det_pos (f 0))
    rw [ContinuousLinearMap.det, he]
    exact one_pos
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0U
  obtain ⟨δ, ⟨G, hG, hGe⟩, hδ0, hδ⟩ := ((LocalDiffeotopy.exists_isSupportedDiffeotopic_germ hU h0U
    hf hf0 hdet two_pos).and (Ioo_mem_nhdsGT (show (0 : ℝ) < r / 2 by positivity))).exists
  refine ⟨δ, G, hδ0, hG, fun q hq => ?_⟩
  rw [comp_apply, hGe q hq, hφf _ (hrU ?_), slabBoxPoint_eq, map_smul]
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hδ0.le]
  nlinarith [mem_closedBall_zero_iff.1 hq]

/-- Models with a given tail shrink inside the chart and leave the same horizontal rays. -/
theorem exists_shrunk (h : IsSlabChart φ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (T : Set E) :
    ∃ R : Set (E × E),
      (∀ x ∈ R, ∃ q ∈ modelBox, q 2 = 0 ∧ q ∉ (ε • ·) '' modelBox ∧ φ q = x.1) ∧
      ∀ {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}
        {S : Set E} {K : Set (E × E)}, HasTail S T → IsSlabBand e γ W → IsSlabModel φ S K γ W →
        ∃ γ' W', IsSlabBand e γ' W' ∧ SlabHomotopic e (γ, W) (γ', W') ∧
          IsSlabModel (fun q => φ (ε • q)) S (K ∪ R) γ' W' := by
  set C : Set E := {q | ‖q‖ ^ 2 ≤ 9 / 10}
  have hC : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
      ((Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun q hq => ?_)
    rw [mem_closedBall_zero_iff]
    have hq' : ‖q‖ ^ 2 ≤ 9 / 10 := hq
    nlinarith [norm_nonneg q]
  have hCbox : C ⊆ modelBox := fun q hq i => by
    have hq' : ‖q‖ ^ 2 ≤ 9 / 10 := hq
    refine (PiLp.norm_apply_le q i).trans_lt ?_
    nlinarith [norm_nonneg q]
  have hout : ∀ q ∉ C, shrink ε 1 q = q := fun q hq => Skein.SpaceBracket.shrink_of_notMem 1 hq
  have hinj := Skein.SpaceBracket.injective_shrink hε0 (by linarith) 1
  have hG : IsSupportedDiffeotopic (shrink ε 1) :=
    ⟨shrink ε, C, hC, Skein.SpaceBracket.contDiff_shrink,
      fun s _ => Skein.SpaceBracket.shrink_of_notMem s, Skein.SpaceBracket.shrink_zero, rfl,
      Skein.SpaceBracket.injective_shrink hε0 (by linarith),
      Skein.SpaceBracket.injective_fderiv_shrink hε0 (by linarith)⟩
  set P : TangentBundle (𝓡 3) E → E × E := fun y => (φ y.proj, fderiv ℝ φ y.proj y.2) with hP
  refine ⟨P '' shrunkRays ε {q ∈ T | q 2 = 0}, ?_, fun {n m a l e γ W S K} hS hb hm => ?_⟩
  · rintro _ ⟨_, ⟨q, ⟨⟨⟨-, hq2⟩, hq⟩, hnot⟩, rfl⟩, rfl⟩
    refine ⟨shrink ε 1 q, ?_, by simp [shrink, hq2], hnot, rfl⟩
    by_cases hs : shrink ε 1 q ∈ C
    · exact hCbox hs
    · rwa [hinj (hout _ hs)]
  obtain ⟨γ', W', hb', hh, hm'⟩ := hm.exists_comp (h.contDiff.differentiable (by simp)) h hG hb
  have hK : pushFramedPoint (extendById φ (shrink ε 1)) '' K = K :=
    (image_congr fun x hx => pushFramedPoint_eq_self <| by
      filter_upwards [(hC.image h.isOpenEmbedding.continuous).isClosed.isOpen_compl.mem_nhds
        (show x.1 ∈ (φ '' C)ᶜ from fun hx' =>
          disjoint_left.1 hm.disjoint (mem_image_of_mem _ hx) (image_mono hCbox hx'))] with y hy
      exact extendById_of_notMem h.isOpenEmbedding (g := fun _ => shrink ε 1)
        (fun _ => hout) (s := 0) hy).trans (image_id' K)
  rw [hK, show extendById φ (shrink ε 1) ∘ φ = φ ∘ shrink ε 1 from
    funext fun q => extendById_apply h.isOpenEmbedding.injective _ q] at hm'
  have hT : {q ∈ T | q 2 = 0} = T := sep_eq_self_iff_mem_true.2 hS.horizontal
  rw [hT]
  refine ⟨γ', W', hb', hh, ?_, ?_⟩
  · rw [hm'.framedPoints_eq, union_assoc]
    refine congrArg₂ (· ∪ ·) rfl ?_
    have hd := h.contDiff.differentiable (by simp)
    calc _ = P '' (shrunkPoint ε '' (S ∩ modelBox)) := by
          rw [image_image]
          refine image_congr fun q hq => ?_
          have hs : Differentiable ℝ (shrink ε 1) := ((Skein.SpaceBracket.contDiff_shrink
            (ε := ε)).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
          rw [← Skein.SpaceBracket.tangentMap_shrink hS hq.1, fderiv_comp q (hd _) (hs q)]
          simp only [P, tangentMap, mfderiv_eq_fderiv]
          rfl
      _ = _ := by
          rw [Skein.SpaceBracket.shrink_localPiece hε0 hε hS, image_union, union_comm, image_image]
          refine congrArg₂ (· ∪ ·) rfl (image_congr fun q _ => ?_)
          rw [show fderiv ℝ (fun x => φ (ε • x)) q =
              (fderiv ℝ φ (ε • q)).comp (ε • ContinuousLinearMap.id ℝ E) from
            ((hd _).hasFDerivAt.comp q ((hasFDerivAt_id q).const_smul ε)).fderiv]
          rfl
  · rw [disjoint_left]
    rintro _ ⟨x, hx | ⟨_, ⟨q, ⟨-, hnot⟩, rfl⟩, rfl⟩, rfl⟩ ⟨z, hz, he⟩
    · refine disjoint_left.1 hm.disjoint (mem_image_of_mem _ hx) ⟨ε • z, fun i => ?_, he⟩
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hε0]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans_lt (hz i)
    · exact hnot ⟨z, hz, h.isOpenEmbedding.injective he⟩

end IsSlabChart

end Canon
