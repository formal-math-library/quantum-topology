import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ConeGerms
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleBijection
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SourceBasin
import Mathlib.Data.Fintype.Card

/-!
# Lower parts with equally many saddles

The basin of the source is space with the radial flow, so an identification commuting with the
flows is a diffeomorphism of punctured space commuting with dilations. Chosen to carry the feet of
the branches into the saddles of index one, with the slices of the saddle charts there, to those
of a second flow, it extends linearly over the saddles. So the lower parts of two flows with
equally many saddles of index one are identified.

## Main results

* `HeegaardFlow.nonempty_lowEquiv_of_card_eq`.
-/

noncomputable section

open Set Function Filter Real Module
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow

open GraphSplitting Cone

variable {M : ClosedOrientedManifold 3} (H : HeegaardFlow M)

/-- The parameter of the flow box at the point `(σ, 0, 0)` of the first axis: a point of the slice
at height `σ`, moved by the linear flow. -/
def footSlab (σ : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  linFlow 1 (z 0) !₂[σ, z 1, z 2]

/-- The coordinates of a point of the flow box. -/
theorem footSlab_eq (σ : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    footSlab σ z = !₂[exp (-z 0) * σ, exp (z 0) * z 1, exp (z 0) * z 2] := by
  ext l
  fin_cases l <;> simp [footSlab, morseSign]

/-- The flow box at a point off the plane of the last two coordinates is a diffeomorphism onto a
half space. -/
theorem isLocalDiffeomorph_footSlab {σ : ℝ} (hσ : σ ≠ 0) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (footSlab σ) := by
  have hp : ∀ l, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => z l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff
  have hpi : 0 < σ * σ := mul_self_pos.2 hσ
  let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) ∞ :=
    { toFun := footSlab σ
      invFun := fun u => !₂[-log (u 0 / σ), u 0 / σ * u 1, u 0 / σ * u 2]
      source := univ
      target := {u | 0 < u 0 / σ}
      map_source' := fun z _ => by simp [footSlab_eq, hσ, exp_pos]
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => by
        ext l
        fin_cases l <;> simp [footSlab_eq, hσ, exp_neg]
      right_inv' := fun u hu => by
        have hne : u 0 ≠ 0 := fun h => by simp [h] at hu
        ext l
        fin_cases l <;> simp [footSlab_eq, exp_neg, exp_log hu] <;> field_simp
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.div_const σ)
      contMDiffOn_toFun := by
        refine ContDiff.contMDiff ?_ |>.contMDiffOn
        rw [show footSlab σ = fun z : EuclideanSpace ℝ (Fin 3) =>
          !₂[exp (-z 0) * σ, exp (z 0) * z 1, exp (z 0) * z 2] from funext (footSlab_eq σ)]
        refine (contDiff_piLp 2).2 fun l => ?_
        fin_cases l
        exacts [(hp 0).neg.exp.mul contDiff_const, (hp 0).exp.mul (hp 1), (hp 0).exp.mul (hp 2)]
      contMDiffOn_invFun := fun u hu => by
        refine ((contDiffAt_piLp 2).2 fun l => ?_).contMDiffAt.contMDiffWithinAt
        have h : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v 0 / σ) u :=
          ((hp 0).div_const σ).contDiffAt
        fin_cases l
        exacts [(h.log (ne_of_gt hu)).neg, h.mul (hp 1).contDiffAt, h.mul (hp 2).contDiffAt] }
  exact fun z => ⟨Φ, mem_univ z, fun _ _ => rfl⟩

/-- The flow box starts at the point of the axis. -/
theorem footSlab_zero (σ : ℝ) : footSlab σ 0 = axisPoint σ := by
  ext l; fin_cases l <;> simp [footSlab_eq, axisPoint]

/-- Cubes about the origin are convex. -/
theorem convex_coordBox (r : ℝ) : Convex ℝ (coordBox r : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro x hx y hy a b ha hb hab l
  calc |(a • x + b • y) l| ≤ |a * x l| + |b * y l| := by simpa using abs_add_le (a * x l) (b * y l)
    _ = a * |x l| + b * |y l| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hx l) ha) (mul_le_mul_of_nonneg_left (hy l) hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- The inverse of a positive linear chart preserves orientations on a cube in the target. -/
theorem preservesOrientationAt_chart_symm {q : M.carrier} {i : ℕ}
    {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (hc : IsLinearChart H.field q i φ) {r : ℝ} (hr : 0 ≤ r) (hsub : coordBox r ⊆ φ.target)
    (hpos : PreservesOrientationAt (standardOrientation 3) M.orientation φ.symm 0)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ coordBox r) :
    PreservesOrientationAt (standardOrientation 3) M.orientation φ.symm y :=
  PreservesOrientationAt.of_isPreconnected (convex_coordBox r).isPreconnected
    (fun v hv => (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hc.mem_atlas
      (hsub hv)).contMDiffAt.of_le (by simp))
    (fun v hv => bijective_differential
      (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hc.mem_atlas (hsub hv)) (by simp))
    (fun l => by simpa using hr) hpos hy

/-- An orbit from a zero of index at most one lies in the lower part. -/
theorem mem_lowPart_of_tendsto_atBot {x p : M.carrier} {i : ℕ} (hi : i ≤ 1) (hp : p ∈ H.zeros i)
    (hx : Tendsto (fun t => H.flow t x) atBot (𝓝 p)) : x ∈ H.lowPart := by
  rw [mem_lowPart_iff]
  rintro (h | ⟨q, hq, hlim⟩)
  · have hconst : Tendsto (fun t => H.flow t x) atBot (𝓝 x) := by
      simp only [H.flow_zero_eq h]; exact tendsto_const_nhds
    exact LinearZeroFlow.notMem_zeros_of_le_one hi (by norm_num)
      (tendsto_nhds_unique hconst hx ▸ hp) h
  · exact LinearZeroFlow.notMem_zeros_of_le_one hi le_rfl (tendsto_nhds_unique hlim hx ▸ hp) hq

/-- The source comes from itself. -/
theorem tendsto_source : Tendsto (fun t => H.flow t H.source) atBot (𝓝 H.source) := by
  simp only [H.flow_source]; exact tendsto_const_nhds

/-- What comes from a saddle of index one is not the source. -/
theorem ne_source_of_tendsto_atBot {x q : M.carrier} (hq : q ∈ H.zeros 1)
    (hx : Tendsto (fun t => H.flow t x) atBot (𝓝 q)) : x ≠ H.source := fun h =>
  H.ne_source_of_mem_zeros_one hq (tendsto_nhds_unique (h ▸ hx) H.tendsto_source)

section Saddle

variable {q : M.carrier} {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
  (hc : IsLinearChart H.field q 1 φ) {r : ℝ} (hr : 0 < r) (hsub : coordBox r ⊆ φ.target)
include hc hr hsub

/-- The points of the first axis tend to the saddle. -/
theorem tendsto_atTop_axisPoint {σ : ℝ} (hσ : |σ| ≤ r) :
    Tendsto (fun t => H.flow t (φ.symm (axisPoint σ))) atTop (𝓝 q) := by
  have hb := axisPoint_mem_coordBox hσ
  refine (hc.tendsto_atTop_iff H.isFlow H.contMDiff_field hr hsub).2 ⟨0, ?_⟩
  rw [H.isFlow.map_zero]
  refine ⟨φ.map_target (hsub hb), by rw [φ.right_inv (hsub hb)]; exact hb, fun l hl => ?_⟩
  rw [φ.right_inv (hsub hb)]
  rw [morseSign_eq_one_iff] at hl
  fin_cases l <;> simp [axisPoint] at hl ⊢

/-- The points of the first axis, other than the origin, come from the source. -/
theorem tendsto_atBot_axisPoint (hq : q ∈ H.zeros 1) {σ : ℝ} (hσ : |σ| ≤ r) (h0 : σ ≠ 0) :
    Tendsto (fun t => H.flow t (φ.symm (axisPoint σ))) atBot (𝓝 H.source) ∧
      φ.symm (axisPoint σ) ≠ H.source := by
  have hlim := H.tendsto_atTop_axisPoint hc hr hsub hσ
  have hne : φ.symm (axisPoint σ) ≠ q := fun e => h0 (by
    have h := congrArg φ e
    rw [φ.right_inv (hsub (axisPoint_mem_coordBox hσ)), hc.map_center] at h
    simpa [axisPoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h)
  obtain ⟨p, hp, hp'⟩ := H.hasBranchesToExtrema.1 _ q hq hne hlim
  refine ⟨H.mem_zeros_zero_iff.1 hp ▸ hp', fun e => ?_⟩
  rw [e] at hlim
  simp only [H.flow_source] at hlim
  exact H.ne_source_of_mem_zeros_one hq (tendsto_nhds_unique tendsto_const_nhds hlim).symm

omit hr in
/-- On one orbit there are no points of both halves of the axis. -/
theorem pos_of_flow_axisPoint {σ τ t : ℝ} (hσ : |σ| ≤ r) (hτ : |τ| ≤ r) (hτ0 : τ ≠ 0)
    (h : φ.symm (axisPoint σ) = H.flow t (φ.symm (axisPoint τ))) : 0 < σ * τ := by
  rcases le_total 0 t with ht | ht
  · have hm : linFlow 1 t (axisPoint τ) ∈ coordBox r := linFlow_mem_coordBox_of_zero (d := 1)
      (.inl rfl) (axisPoint_mem_coordBox hτ) (fun l hl => by
        rw [morseSign_eq_one_iff] at hl; fin_cases l <;> simp [axisPoint] at hl ⊢) (by simpa)
    rw [hc.flow_symm H.isFlow H.contMDiff_field hsub (axisPoint_mem_coordBox hτ) hm] at h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
      (φ.symm.injOn (hsub (axisPoint_mem_coordBox hσ)) (hsub hm) h)
    simp [axisPoint, morseSign] at this
    rw [this, mul_assoc]
    exact mul_pos (exp_pos _) (mul_self_pos.2 hτ0)
  · have hm : linFlow 1 (-t) (axisPoint σ) ∈ coordBox r := linFlow_mem_coordBox_of_zero (d := 1)
      (.inl rfl) (axisPoint_mem_coordBox hσ) (fun l hl => by
        rw [morseSign_eq_one_iff] at hl; fin_cases l <;> simp [axisPoint] at hl ⊢) (by simpa)
    have h' := congrArg (H.flow (-t)) h
    rw [H.isFlow.neg_apply,
      hc.flow_symm H.isFlow H.contMDiff_field hsub (axisPoint_mem_coordBox hσ) hm] at h'
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
      (φ.symm.injOn (hsub hm) (hsub (axisPoint_mem_coordBox hτ)) h')
    simp [axisPoint, morseSign] at this
    have hσ0 : σ ≠ 0 := fun e => hτ0 (by rw [← this, e, mul_zero])
    rw [← this, ← mul_assoc, mul_comm σ, mul_assoc]
    exact mul_pos (exp_pos _) (mul_self_pos.2 hσ0)

/-- In a box, the points with first coordinate zero come from the saddle. -/
theorem tendsto_atBot_saddle {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ coordBox r) (h0 : y 0 = 0) :
    Tendsto (fun t => H.flow t (φ.symm y)) atBot (𝓝 q) := by
  refine (hc.tendsto_atBot_iff H.isFlow H.contMDiff_field hr hsub).2 ⟨0, ?_⟩
  rw [H.isFlow.map_zero]
  refine ⟨φ.map_target (hsub hy), by rw [φ.right_inv (hsub hy)]; exact hy, fun l hl => ?_⟩
  rw [φ.right_inv (hsub hy)]
  rw [morseSign_eq_neg_one_iff] at hl
  rw [show l = 0 from Fin.ext (by simpa using hl)]
  exact h0

end Saddle

/-- A point off the plane of the last two coordinates flows backwards to a slice at distance `η`,
without its last two coordinates growing. -/
theorem exists_slice {η : ℝ} {y : EuclideanSpace ℝ (Fin 3)} (hy0 : y 0 ≠ 0) (hy : |y 0| ≤ η) :
    ∃ (b : Bool) (s : ℝ) (z : EuclideanSpace ℝ (Fin 3)), (∀ l, |z l| ≤ |y l|) ∧ z 0 = 0 ∧
      0 ≤ s ∧ linFlow 1 s (footSlab (cond b η (-η)) z) = y := by
  have hpos : 0 < |y 0| := abs_pos.2 hy0
  set s := log (η / |y 0|)
  have hexp : exp s = η / |y 0| := exp_log (div_pos (hpos.trans_le hy) hpos)
  have hs : 0 ≤ s := log_nonneg ((one_le_div hpos).2 hy)
  have hη : η ≠ 0 := (hpos.trans_le hy).ne'
  refine ⟨decide (0 < y 0), s, !₂[0, exp (-s) * y 1, exp (-s) * y 2], fun l => ?_, by simp, hs, ?_⟩
  · have h1 : exp (-s) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 hs)
    fin_cases l <;> simp [abs_mul] <;> exact mul_le_of_le_one_left (abs_nonneg _) h1
  · ext l
    fin_cases l <;> simp [footSlab_eq, morseSign, exp_neg, hexp]
    · rcases lt_or_gt_of_ne hy0 with h | h
      · simp [not_lt_of_gt h, abs_of_neg h]; field_simp
      · simp [h, abs_of_pos h]; field_simp
    · field_simp
    · field_simp

/-- The cone germ of the flow box at a foot, read in a basin chart. -/
def footGerm (E : EuclideanSpace ℝ (Fin 3) → M.carrier)
    (φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  invFun E (φ.symm (footSlab σ z))

variable {H} in
/-- The germ at a foot off the ray is a cone germ, with the orientation of its flow box. -/
theorem IsBasinChart.isConeGerm_footGerm {E : EuclideanSpace ℝ (Fin 3) → M.carrier}
    (hE : H.IsBasinChart E) {q : M.carrier}
    {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (hc : IsLinearChart H.field q 1 φ) {r : ℝ} (hr : 0 < r) (hsub : coordBox r ⊆ φ.target)
    (hpos : PreservesOrientationAt (standardOrientation 3) M.orientation φ.symm 0)
    (hq : q ∈ H.zeros 1) {σ : ℝ} (hσ : |σ| < r) (h0 : σ ≠ 0)
    (hray : footGerm E φ σ 0 ∈ offRay) :
    IsConeGerm (footGerm E φ σ) ∧
      ∀ o, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace o) (standardOrientation 3)
          (footSlab σ) 0 →
        PreservesOrientationAt (ManifoldOrientation.ofVectorSpace o) (standardOrientation 3)
          (footGerm E φ σ) 0 := by
  have hb : footSlab σ 0 ∈ coordBox r := footSlab_zero σ ▸ axisPoint_mem_coordBox hσ.le
  have hrange : φ.symm (footSlab σ 0) ∈ range E := by
    rw [footSlab_zero]
    exact hE.mem_range_iff.2 (H.tendsto_atBot_axisPoint hc hr hsub hq hσ.le h0).1
  have hs : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ.symm (footSlab σ 0) :=
    isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hc.mem_atlas (hsub hb)
  have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ.symm ∘ footSlab σ) 0 :=
    (isLocalDiffeomorph_footSlab h0 0).comp (K := 𝓡 3) (P := M.carrier) (g := φ.symm) (hg := hs)
  refine ⟨⟨h2.comp (K := 𝓡 3) (P := EuclideanSpace ℝ (Fin 3)) (g := invFun E)
    (hg := hE.isLocalDiffeomorphAt_invFun hrange), hray, ?_⟩, fun o ho => ?_⟩
  · have hcoord : ∀ l, |!₂[σ, (0 : ℝ), 0] l| < r := fun l => by fin_cases l <;> simp [hσ, hr]
    have hop : IsOpen {v : EuclideanSpace ℝ (Fin 3) | ∀ l, |v l| < r} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun l =>
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.abs continuous_const
    have h3 : Continuous fun z : EuclideanSpace ℝ (Fin 3) => join (0, planeProj z) :=
      join.continuous.comp (continuous_const.prodMk planeProj.continuous)
    have h3' : Tendsto (fun z : EuclideanSpace ℝ (Fin 3) => join (0, planeProj z)) (𝓝 0) (𝓝 0) := by
      have := h3.tendsto 0
      rwa [_root_.map_zero planeProj, Prod.mk_zero_zero, _root_.map_zero] at this
    have hfc := (isLocalDiffeomorph_footSlab h0).contMDiff.continuous
    have hz : footSlab σ 0 ∈ {v : EuclideanSpace ℝ (Fin 3) | ∀ l, |v l| < r} := by
      rw [footSlab_zero]; exact hcoord
    have hopen : IsOpen (range E) := hE.isLocalDiffeomorph.isOpen_range
    filter_upwards [(hfc.tendsto 0).eventually (hop.mem_nhds hz),
      h3'.eventually ((hfc.tendsto 0).eventually (hop.mem_nhds hz)),
      h3'.eventually (h2.contMDiffAt.continuousAt.preimage_mem_nhds (hopen.mem_nhds hrange))]
      with z hz1 hz2 hz3
    have e : footSlab σ z = linFlow 1 (z 0) (footSlab σ (join (0, planeProj z))) := by
      ext l
      fin_cases l <;> simp [footSlab_eq, morseSign]
    change invFun E (φ.symm (footSlab σ z)) = exp (z 0) • invFun E (φ.symm _)
    rw [← hE.invFun_flow (x := φ.symm (footSlab σ (join (0, planeProj z)))) hz3 (z 0),
      hc.flow_symm H.isFlow H.contMDiff_field hsub (fun l => (hz2 l).le)
        (e ▸ fun l => (hz1 l).le), ← e]
  · exact (hE.preservesOrientationAt_invFun hrange).comp (f := φ.symm ∘ footSlab σ)
      ((H.preservesOrientationAt_chart_symm hc hr.le hsub hpos hb).comp ho
        (hs.mdifferentiableAt (by simp))
        ((isLocalDiffeomorph_footSlab h0 0).mdifferentiableAt (by simp)))
      ((hE.isLocalDiffeomorphAt_invFun hrange).mdifferentiableAt (by simp))
      (h2.mdifferentiableAt (by simp))

/-- The basin of the source and the orbits of small boxes about all saddles of index one make up
the punctured lower part, in which the punctured basin is dense. -/
theorem extensionDomain_basin {E : EuclideanSpace ℝ (Fin 3) → M.carrier} (hE : H.IsBasinChart E)
    {κ : Type*} {v : κ → M.carrier} (hmem : ∀ u, v u ∈ H.zeros 1)
    (hsurj : ∀ q ∈ H.zeros 1, ∃ u, v u = q)
    {c : κ → OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (hc : ∀ u, IsLinearChart H.field (v u) 1 (c u))
    {U : κ → Set (EuclideanSpace ℝ (Fin 3))} (hU : ∀ u, IsOpen (U u)) (hU0 : ∀ u, 0 ∈ U u)
    (hUc : ∀ u, U u ⊆ (c u).target)
    (hon : ∀ u, ∀ y ∈ U u, y 0 = 0 →
      Tendsto (fun t => H.flow t ((c u).symm y)) atBot (𝓝 (v u)))
    (hoff : ∀ u, ∀ y ∈ U u, y 0 ≠ 0 → (c u).symm y ∈ range E \ {H.source}) :
    extensionDomain H.flow (range E \ {H.source}) c U =
        (H.lowPart : Set M.carrier) \ {H.source} ∧
      (H.lowPart : Set M.carrier) \ {H.source} ⊆ closure (range E \ {H.source}) := by
  set W := range E \ {H.source}
  have hWsub : W ⊆ (H.lowPart : Set M.carrier) \ {H.source} := fun z hz =>
    ⟨H.mem_lowPart_of_tendsto_atBot zero_le_one (H.mem_zeros_zero_iff.2 rfl)
      (hE.mem_range_iff.1 hz.1), hz.2⟩
  have hinv : ∀ x t, x ∈ W → H.flow t x ∈ W := fun x t hx =>
    ⟨hE.flow_mem_range hx.1 t, fun h => hx.2 ((H.flow_eq_source_iff t).1 h)⟩
  have heq : extensionDomain H.flow W c U = (H.lowPart : Set M.carrier) \ {H.source} := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hWsub hx
      obtain ⟨u, t, ht, hty⟩ := mem_iUnion.1 hx
      refine (H.flow_mem_punctured_iff t).1 ?_
      rw [← (c u).left_inv ht]
      by_cases h0 : c u (H.flow t x) 0 = 0
      · exact ⟨H.mem_lowPart_of_tendsto_atBot le_rfl (hmem u) (hon u _ hty h0),
          H.ne_source_of_tendsto_atBot (hmem u) (hon u _ hty h0)⟩
      · exact hWsub (hoff u _ hty h0)
    · rintro ⟨hx, hxs⟩
      rcases H.exists_tendsto_atBot_of_mem_lowPart hx with h | ⟨q, hq, hlim⟩
      · exact .inl ⟨hE.mem_range_iff.2 h, hxs⟩
      · obtain ⟨u, rfl⟩ := hsurj q hq
        exact .inr (mem_iUnion.2 ⟨u, ((hlim.eventually
          ((c u).open_source.eventually_mem (hc u).mem_source)).and (hlim.eventually
            (((c u).continuousAt (hc u).mem_source).preimage_mem_nhds (by
              rw [(hc u).map_center]; exact (hU u).mem_nhds (hU0 u))))).exists⟩)
  refine ⟨heq, fun x hx => ?_⟩
  rcases heq.symm ▸ hx with hx | hx
  · exact subset_closure hx
  obtain ⟨u, t, ht, hty⟩ := mem_iUnion.1 hx
  have hdense : c u (H.flow t x) ∈ closure (U u ∩ {y | y 0 ≠ 0}) := by
    set y := c u (H.flow t x)
    have hlim : Tendsto (fun s : ℝ => y + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (𝓝[≠] 0) (𝓝 y) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have hf : Continuous fun s : ℝ => y + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using hf.tendsto 0
    by_cases h0 : y 0 = 0
    · refine mem_closure_of_tendsto hlim ?_
      filter_upwards [hlim.eventually ((hU u).mem_nhds hty), self_mem_nhdsWithin] with s hs hs0
      exact ⟨hs, by simpa [h0] using hs0⟩
    · exact subset_closure ⟨hty, h0⟩
  have hcc : (c u).symm (c u (H.flow t x)) ∈ closure W := by
    refine closure_mono ?_ (((c u).continuousAt_symm
      (hUc u hty)).continuousWithinAt.mem_closure_image hdense)
    rintro _ ⟨y, ⟨hy, hy0⟩, rfl⟩
    exact hoff u y hy hy0
  rw [(c u).left_inv ht] at hcc
  have := (H.isFlow.contMDiff_time (-t)).continuous.continuousWithinAt.mem_closure_image hcc
  rw [H.isFlow.neg_apply] at this
  exact closure_mono (image_subset_iff.2 fun z hz => hinv z (-t) hz) this

/-- Feet of different half axes at saddles lie on different rays. -/
theorem injective_footRays {E : EuclideanSpace ℝ (Fin 3) → M.carrier}
    (hE : H.IsBasinChart E) {κ : Type*} {v : κ → M.carrier} (hv : Injective v)
    (hmem : ∀ u, v u ∈ H.zeros 1)
    {c : κ → OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))} {a η : κ → ℝ}
    (hc : ∀ u, IsSaddleChart H.toLinearZeroFlow M.orientation (v u) (c u) (a u))
    (hη : ∀ u, 0 < η u) (hηa : ∀ u, η u < 2 * a u)
    (hray : ∀ i : κ × Bool, footGerm E (c i.1) (cond i.2 (η i.1) (-η i.1)) 0 ∈ offRay)
    {a₁ a₂ : κ × Bool}
    (h : planeProj (coneCoord (footGerm E (c a₁.1) (cond a₁.2 (η a₁.1) (-η a₁.1)) 0)) =
      planeProj (coneCoord (footGerm E (c a₂.1) (cond a₂.2 (η a₂.1) (-η a₂.1)) 0))) : a₁ = a₂ := by
  have hr : ∀ u, 0 < 2 * a u := fun u => (hη u).trans (hηa u)
  have habs : ∀ i : κ × Bool, |cond i.2 (η i.1) (-η i.1)| ≤ 2 * a i.1 := fun i => by
    rcases i with ⟨u, _ | _⟩ <;> simp [abs_of_pos (hη u), (hηa u).le]
  have hne : ∀ i : κ × Bool, cond i.2 (η i.1) (-η i.1) ≠ 0 := fun i => by
    rcases i with ⟨u, _ | _⟩ <;> simp [(hη u).ne']
  have hval : ∀ i : κ × Bool, E (footGerm E (c i.1) (cond i.2 (η i.1) (-η i.1)) 0) =
      (c i.1).symm (axisPoint (cond i.2 (η i.1) (-η i.1))) := fun i => by
    rw [footGerm, footSlab_zero]
    exact invFun_eq (hE.mem_range_iff.2 (H.tendsto_atBot_axisPoint (hc i.1).chart (hr i.1)
      (hc i.1).subset_target (hmem i.1) (habs i) (hne i)).1)
  obtain ⟨t, ht⟩ : ∃ t, footGerm E (c a₁.1) (cond a₁.2 (η a₁.1) (-η a₁.1)) 0 =
      exp t • footGerm E (c a₂.1) (cond a₂.2 (η a₂.1) (-η a₂.1)) 0 :=
    ⟨coneCoord (footGerm E (c a₁.1) (cond a₁.2 (η a₁.1) (-η a₁.1)) 0) 0 -
      coneCoord (footGerm E (c a₂.1) (cond a₂.2 (η a₂.1) (-η a₂.1)) 0) 0, by
      rw [← coneMap_coneCoord (hray a₁), ← coneMap_coneCoord (hray a₂), ← coneMap_add_height,
        coneCoord_coneMap, coneCoord_coneMap, add_sub_cancel, ← h, join_planeProj]⟩
  have hxy := congrArg E ht
  rw [hE.map_exp_smul, hval, hval] at hxy
  have hlim := H.tendsto_atTop_axisPoint (hc a₂.1).chart (hr a₂.1) (hc a₂.1).subset_target
    (habs a₂)
  rw [← H.tendsto_atTop_flow_iff t, ← hxy] at hlim
  obtain ⟨u, b⟩ := a₁
  obtain ⟨u', b'⟩ := a₂
  obtain rfl : u = u' := hv (tendsto_nhds_unique
    (H.tendsto_atTop_axisPoint (hc u).chart (hr u) (hc u).subset_target (habs (u, b))) hlim)
  have hpos := H.pos_of_flow_axisPoint (hc u).chart (hc u).subset_target (habs (u, b))
    (habs (u, b')) (hne (u, b')) hxy
  have := hη u
  cases b <;> cases b'
  · rfl
  · simp only [cond_false, cond_true] at hpos; nlinarith
  · simp only [cond_false, cond_true] at hpos; nlinarith
  · rfl

/-- The lower parts of two flows with one source and one sink and equally many saddles of index
one are identified. -/
theorem nonempty_lowEquiv_of_card_eq {M₁ M₂ : ClosedOrientedManifold 3} {H₁ : HeegaardFlow M₁}
    {H₂ : HeegaardFlow M₂} (hcard : (H₁.zeros 1).card = (H₂.zeros 1).card) :
    Nonempty (LowEquiv H₁ H₂) := by
  classical
  let e : (H₁.zeros 1) ≃ (H₂.zeros 1) := Finset.equivOfCardEq hcard
  choose c a hca using fun v : (H₁.zeros 1) =>
    exists_isSaddleChart H₁.toLinearZeroFlow M₁.orientation v.2
  choose c' a' hca' using fun v : (H₁.zeros 1) =>
    exists_isSaddleChart H₂.toLinearZeroFlow M₂.orientation (e v).2
  set η : (H₁.zeros 1) → ℝ := fun v => min (a v) (a' v)
  have hη : ∀ v, 0 < η v ∧ η v < 2 * a v ∧ η v < 2 * a' v := fun v =>
    ⟨lt_min (hca v).pos (hca' v).pos,
      (min_le_left _ _).trans_lt (by linarith [(hca v).pos]),
      (min_le_right _ _).trans_lt (by linarith [(hca' v).pos])⟩
  set σ : (H₁.zeros 1) × Bool → ℝ := fun i => cond i.2 (η i.1) (-η i.1)
  have hσ : ∀ i, |σ i| = η i.1 := fun i => by
    rcases i with ⟨v, _ | _⟩ <;> simp [σ, abs_of_pos (hη v).1]
  have hσ0 : ∀ i, σ i ≠ 0 := fun i => by
    rw [← abs_pos, hσ]; exact (hη i.1).1
  have hr : ∀ v, 0 < 2 * a v := fun v => by linarith [(hca v).pos]
  have hr' : ∀ v, 0 < 2 * a' v := fun v => by linarith [(hca' v).pos]
  have hσr : ∀ i, |σ i| < 2 * a i.1 ∧ |σ i| < 2 * a' i.1 := fun i => by
    rw [hσ]; exact (hη i.1).2
  -- the feet and the basin charts
  have hfoot := fun i => H₁.tendsto_atBot_axisPoint (hca i.1).chart (hr i.1)
    (hca i.1).subset_target i.1.2 (hσr i).1.le (hσ0 i)
  have hfoot' := fun i => H₂.tendsto_atBot_axisPoint (hca' i.1).chart (hr' i.1)
    (hca' i.1).subset_target (e i.1).2 (hσr i).2.le (hσ0 i)
  obtain ⟨E, hE, hEray⟩ := H₁.exists_isBasinChart_offRay
    (range fun i => (c i.1).symm (axisPoint (σ i))) (finite_range _)
    (by rintro ⟨i, hi⟩; exact (hfoot i).2 hi)
  obtain ⟨E', hE', hEray'⟩ := H₂.exists_isBasinChart_offRay
    (range fun i => (c' i.1).symm (axisPoint (σ i))) (finite_range _)
    (by rintro ⟨i, hi⟩; exact (hfoot' i).2 hi)
  set P := fun i => footGerm E (c i.1) (σ i)
  set Q := fun i => footGerm E' (c' i.1) (σ i)
  have hEP : ∀ i, E (P i 0) = (c i.1).symm (axisPoint (σ i)) := fun i => by
    change E (invFun E _) = _
    rw [footSlab_zero, invFun_eq (hE.mem_range_iff.2 (hfoot i).1)]
  have hEQ : ∀ i, E' (Q i 0) = (c' i.1).symm (axisPoint (σ i)) := fun i => by
    change E' (invFun E' _) = _
    rw [footSlab_zero, invFun_eq (hE'.mem_range_iff.2 (hfoot' i).1)]
  have hPm : ∀ i, P i 0 ∈ offRay := fun i => hEray _ ⟨i, (hEP i).symm⟩
  have hQm : ∀ i, Q i 0 ∈ offRay := fun i => hEray' _ ⟨i, (hEQ i).symm⟩
  have hP := fun i => hE.isConeGerm_footGerm (hca i.1).chart (hr i.1) (hca i.1).subset_target
    (hca i.1).positive i.1.2 (hσr i).1 (hσ0 i) (hPm i)
  have hQ := fun i => hE'.isConeGerm_footGerm (hca' i.1).chart (hr' i.1) (hca' i.1).subset_target
    (hca' i.1).positive (e i.1).2 (hσr i).2 (hσ0 i) (hQm i)
  have hPd := fun i j h => injective_footRays H₁ hE (v := fun u : (H₁.zeros 1) => u.1)
    Subtype.val_injective (fun u => u.2) hca (fun u => (hη u).1) (fun u => (hη u).2.1) hPm
    (a₁ := i) (a₂ := j) h
  have hQd := fun i j h => injective_footRays H₂ hE' (v := fun u => (e u).1)
    (Subtype.val_injective.comp e.injective) (fun u => (e u).2) hca' (fun u => (hη u).1)
    (fun u => (hη u).2.2) hQm (a₁ := i) (a₂ := j) h
  obtain ⟨G, G', hG, hG', hG0, hGs, hGd, hGgerm⟩ := exists_scalingDiffeo_germs
    (fun i => (hP i).1) (fun i => (hQ i).1) hPd hQd fun i => by
      obtain ⟨o, ho⟩ : ∃ o, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace o)
          (standardOrientation 3) (footSlab (σ i)) 0 := by
        rcases preservesOrientationAt_or_neg (o := standardOrientation 3)
          (o' := standardOrientation 3)
          (bijective_differential (isLocalDiffeomorph_footSlab (hσ0 i) 0) (by simp)) with hp | hn
        · exact ⟨euclideanOrientation 3, hp⟩
        · refine ⟨-euclideanOrientation 3, ?_⟩
          have : ManifoldOrientation.ofVectorSpace (-euclideanOrientation 3) =
              -standardOrientation 3 := by ext x; rfl
          rw [this]
          exact preservesOrientationAt_neg_left_iff.2 hn
      exact ⟨o, (hP i).2 o ho, (hQ i).2 o ho⟩
  -- the map on the basins
  set W : Set M₁.carrier := range E \ {H₁.source}
  set W' : Set M₂.carrier := range E' \ {H₂.source}
  set g : M₁.carrier → M₂.carrier := fun x => E' (G (invFun E x))
  set g' : M₂.carrier → M₁.carrier := fun x => E (G' (invFun E' x))
  have hG'0 : G' 0 = 0 := by conv_lhs => rw [← hG0]; exact hG 0
  have hne : ∀ {x}, x ∈ W → invFun E x ≠ 0 := fun hx h => hx.2 ((hE.invFun_eq_zero_iff hx.1).1 h)
  have hne' : ∀ {x}, x ∈ W' → invFun E' x ≠ 0 := fun hx h =>
    hx.2 ((hE'.invFun_eq_zero_iff hx.1).1 h)
  have hGne : ∀ {y}, y ≠ 0 → G y ≠ 0 := fun {y} hy h => hy (by rw [← hG y, h, hG'0])
  have hG'ne : ∀ {y}, y ≠ 0 → G' y ≠ 0 := fun {y} hy h => hy (by rw [← hG' y, h, hG0])
  have hW : IsOpen W := hE.isLocalDiffeomorph.isOpen_range.sdiff isClosed_singleton
  have hW' : IsOpen W' := hE'.isLocalDiffeomorph.isOpen_range.sdiff isClosed_singleton
  have hinv : ∀ x t, x ∈ W → H₁.flow t x ∈ W := fun x t hx =>
    ⟨hE.flow_mem_range hx.1 t, fun h => hx.2 ((H₁.flow_eq_source_iff t).1 h)⟩
  have hinv' : ∀ x t, x ∈ W' → H₂.flow t x ∈ W' := fun x t hx =>
    ⟨hE'.flow_mem_range hx.1 t, fun h => hx.2 ((H₂.flow_eq_source_iff t).1 h)⟩
  have hgW : MapsTo g W W' := fun x hx => ⟨mem_range_self _, fun h => hGne (hne hx)
    (hE'.injective (h.trans hE'.map_zero.symm))⟩
  have hgW' : MapsTo g' W' W := fun x hx => ⟨mem_range_self _, fun h => hG'ne (hne' hx)
    (hE.injective (h.trans hE.map_zero.symm))⟩
  have hleft : LeftInvOn g' g W := fun x hx => by
    simp only [g, g', leftInverse_invFun hE'.injective _, hG _, invFun_eq hx.1]
  have hright : LeftInvOn g g' W' := fun x hx => by
    simp only [g, g', leftInverse_invFun hE.injective _, hG' _, invFun_eq hx.1]
  have hgflow : ∀ x t, x ∈ W → g (H₁.flow t x) = H₂.flow t (g x) := fun x t hx => by
    simp only [g, hE.invFun_flow hx.1, hGs, hE'.map_exp_smul]
  have hgd : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x := fun x hx =>
    ((hE.isLocalDiffeomorphAt_invFun hx.1).comp (K := 𝓡 3) (P := EuclideanSpace ℝ (Fin 3))
      (g := G) (hg := (hGd _ (hne hx)).1)).comp (K := 𝓡 3) (P := M₂.carrier) (g := E')
      (hg := hE'.isLocalDiffeomorph _)
  have hgd' : ∀ x ∈ W', IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g' x := fun x hx =>
    ((hE'.isLocalDiffeomorphAt_invFun hx.1).comp (K := 𝓡 3) (P := EuclideanSpace ℝ (Fin 3))
      (g := G') (hg := (hGd _ (hne' hx)).2.1)).comp (K := 𝓡 3) (P := M₁.carrier) (g := E)
      (hg := hE.isLocalDiffeomorph _)
  have hgo : ∀ x ∈ W, PreservesOrientationAt M₁.orientation M₂.orientation g x := fun x hx => by
    have hl := hE.isLocalDiffeomorphAt_invFun hx.1
    have hGl := (hGd _ (hne hx)).1
    exact (hE'.positive _).comp (f := G ∘ invFun E)
      ((hGd _ (hne hx)).2.2.comp (hE.preservesOrientationAt_invFun hx.1)
        (hGl.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp)))
      ((hE'.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((hl.comp (K := 𝓡 3) (P := EuclideanSpace ℝ (Fin 3)) (g := G)
        (hg := hGl)).mdifferentiableAt (by simp))
  -- near each foot the map is the identity of the charts
  have hev : ∀ i, ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
      (c i.1).symm (footSlab (σ i) z) ∈ W ∧ (c' i.1).symm (footSlab (σ i) z) ∈ W' ∧
        g ((c i.1).symm (footSlab (σ i) z)) = (c' i.1).symm (footSlab (σ i) z) := fun i => by
    have h1 : (c i.1).symm (footSlab (σ i) 0) ∈ W := by
      rw [footSlab_zero]; exact ⟨hE.mem_range_iff.2 (hfoot i).1, (hfoot i).2⟩
    have h2 : (c' i.1).symm (footSlab (σ i) 0) ∈ W' := by
      rw [footSlab_zero]; exact ⟨hE'.mem_range_iff.2 (hfoot' i).1, (hfoot' i).2⟩
    have hf := ((isLocalDiffeomorph_footSlab (hσ0 i)).contMDiff.continuous.continuousAt
      (x := (0 : EuclideanSpace ℝ (Fin 3))))
    have hc1 : ContinuousAt (fun z => (c i.1).symm (footSlab (σ i) z)) 0 :=
      ((c i.1).continuousAt_symm ((hca i.1).subset_target (by
        rw [footSlab_zero]; exact axisPoint_mem_coordBox (hσr i).1.le))).comp hf
    have hc2 : ContinuousAt (fun z => (c' i.1).symm (footSlab (σ i) z)) 0 :=
      ((c' i.1).continuousAt_symm ((hca' i.1).subset_target (by
        rw [footSlab_zero]; exact axisPoint_mem_coordBox (hσr i).2.le))).comp hf
    filter_upwards [hc1.preimage_mem_nhds (hW.mem_nhds h1),
      hc2.preimage_mem_nhds (hW'.mem_nhds h2), hGgerm i] with z hz1 hz2 hz
    refine ⟨hz1, hz2, ?_⟩
    change E' (G (footGerm E (c i.1) (σ i) z)) = _
    rw [hz]
    exact invFun_eq hz2.1
  choose δ₀ hδ₀ hδ₀s using fun v => exists_coordBox_subset
    (inter_mem (hev (v, true)) (hev (v, false)))
  set δ := fun v => min (δ₀ v) (η v)
  have hδ : ∀ v, 0 < δ v := fun v => lt_min (hδ₀ v) (hη v).1
  set U : (H₁.zeros 1) → Set (EuclideanSpace ℝ (Fin 3)) := fun v => {y | ∀ l, |y l| < δ v}
  have hU : ∀ v, IsOpen (U v) := fun v => by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun l =>
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.abs continuous_const
  have hU0 : ∀ v, U v ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) := fun v =>
    (hU v).mem_nhds fun l => by simpa using hδ v
  have hU₁ : ∀ v, U v ⊆ coordBox (2 * a v) := fun v y hy l =>
    ((hy l).le.trans (min_le_right _ _)).trans (hη v).2.1.le
  have hU₂ : ∀ v, U v ⊆ coordBox (2 * a' v) := fun v y hy l =>
    ((hy l).le.trans (min_le_right _ _)).trans (hη v).2.2.le
  have hoff : ∀ v, ∀ y ∈ U v, y 0 ≠ 0 → (c v).symm y ∈ W ∧ (c' v).symm y ∈ W' ∧
      g ((c v).symm y) = (c' v).symm y := fun v y hy h0 => by
    obtain ⟨b, s, z, hzl, hz0, -, hzy⟩ :=
      exists_slice h0 ((hy 0).le.trans (min_le_right (δ₀ v) (η v)))
    have hzδ : z ∈ coordBox (δ₀ v) := fun l =>
      (hzl l).trans ((hy l).le.trans (min_le_left _ _))
    have hze : (c v).symm (footSlab (σ (v, b)) z) ∈ W ∧
        (c' v).symm (footSlab (σ (v, b)) z) ∈ W' ∧
          g ((c v).symm (footSlab (σ (v, b)) z)) = (c' v).symm (footSlab (σ (v, b)) z) := by
      cases b
      exacts [(hδ₀s v hzδ).2, (hδ₀s v hzδ).1]
    have hbox : ∀ l, |footSlab (σ (v, b)) z l| ≤ η v := fun l => by
      have h1 := (hzl 1).trans ((hy 1).le.trans (min_le_right (δ₀ v) (η v)))
      have h2 := (hzl 2).trans ((hy 2).le.trans (min_le_right (δ₀ v) (η v)))
      fin_cases l <;> simp [footSlab_eq, hz0, hσ, h1, h2]
    have hzy' : linFlow 1 s (footSlab (σ (v, b)) z) = y := hzy
    have e1 := (hca v).chart.flow_symm H₁.isFlow H₁.contMDiff_field (hca v).subset_target
      (fun l => (hbox l).trans (hη v).2.1.le) (hzy'.symm ▸ hU₁ v hy)
    have e2 := (hca' v).chart.flow_symm H₂.isFlow H₂.contMDiff_field (hca' v).subset_target
      (fun l => (hbox l).trans (hη v).2.2.le) (hzy'.symm ▸ hU₂ v hy)
    rw [hzy'] at e1 e2
    refine ⟨e1 ▸ hinv _ s hze.1, e2 ▸ hinv' _ s hze.2.1, ?_⟩
    rw [← e1, hgflow _ s hze.1, hze.2.2, e2]
  have hon : ∀ v, ∀ y ∈ U v, y 0 = 0 →
      Tendsto (fun t => H₁.flow t ((c v).symm y)) atBot (𝓝 v.1) ∧
        Tendsto (fun t => H₂.flow t ((c' v).symm y)) atBot (𝓝 (e v).1) := fun v y hy h0 =>
    ⟨H₁.tendsto_atBot_saddle (hca v).chart (hr v) (hca v).subset_target (hU₁ v hy) h0,
      H₂.tendsto_atBot_saddle (hca' v).chart (hr' v) (hca' v).subset_target (hU₂ v hy) h0⟩
  have hsign1 : ∀ (y : EuclideanSpace ℝ (Fin 3)),
      (∀ l, morseSign 1 l = -1 → y l = 0) ↔ y 0 = 0 := fun y =>
    ⟨fun h => h 0 (morseSign_eq_neg_one_iff.2 (by simp)), fun h l hl => by
      rw [show l = 0 from Fin.ext (by simpa using morseSign_eq_neg_one_iff.1 hl)]; exact h⟩
  have hout : ∀ v, ∀ y ∈ U v, (c v).symm y ∉ W ↔ y 0 = 0 := fun v y hy =>
    ⟨fun h => by_contra fun h0 => h (hoff v y hy h0).1, fun h0 h =>
      H₁.ne_source_of_mem_zeros_one v.2
        (tendsto_nhds_unique (hon v y hy h0).1 (hE.mem_range_iff.1 h.1))⟩
  have hout' : ∀ v, ∀ y ∈ U v, (c' v).symm y ∉ W' ↔ y 0 = 0 := fun v y hy =>
    ⟨fun h => by_contra fun h0 => h (hoff v y hy h0).2.1, fun h0 h =>
      H₂.ne_source_of_mem_zeros_one (e v).2
        (tendsto_nhds_unique (hon v y hy h0).2 (hE'.mem_range_iff.1 h.1))⟩
  obtain ⟨h, h', hh, -, -, hto, hto', hli, hri, hhd, hhd'⟩ := exists_linear_extension_inverse
    (p := fun v : (H₁.zeros 1) => v.1) (q := fun v => (e v).1)
    (L := fun _ => ContinuousLinearEquiv.refl ℝ _) (U := U) (g := g) (g' := g')
    H₁.isFlow H₂.isFlow H₁.contMDiff_field H₂.contMDiff_field (fun v => (hca v).chart)
    (fun v => (hca' v).chart) hr hr' (fun v => (hca v).subset_target)
    (fun v => (hca' v).subset_target) Subtype.val_injective
    (Subtype.val_injective.comp e.injective) (fun _ _ => rfl) hU hU₁
    (fun v y hy => hU₂ v hy) hW hW' hinv hinv' hgW hgW' hleft hright hgflow hgd hgd' (d := -1)
    (.inr rfl) (fun v y hy => (hout v y hy).trans (hsign1 y).symm)
    (fun v y hy => (hout' v y hy).trans (hsign1 y).symm)
    (fun v y hy hw => (hoff v y hy fun h0 => (hout v y hy).2 h0 hw).2.2)
  -- the domains are the punctured lower parts
  obtain ⟨hdom, hclos⟩ := H₁.extensionDomain_basin hE (v := fun v : (H₁.zeros 1) => v.1)
    (fun v => v.2) (fun q hq => ⟨⟨q, hq⟩, rfl⟩) (fun v => (hca v).chart) hU
    (fun v => mem_of_mem_nhds (hU0 v)) (fun v y hy => (hca v).subset_target (hU₁ v hy))
    (fun v y hy h0 => (hon v y hy h0).1) (fun v y hy h0 => (hoff v y hy h0).1)
  obtain ⟨hdom', -⟩ := H₂.extensionDomain_basin hE' (v := fun v => (e v).1)
    (fun v => (e v).2) (fun q hq => ⟨e.symm ⟨q, hq⟩, by simp⟩) (fun v => (hca' v).chart) hU
    (fun v => mem_of_mem_nhds (hU0 v)) (fun v y hy => (hca' v).subset_target (hU₂ v hy))
    (fun v y hy h0 => (hon v y hy h0).2) (fun v y hy h0 => (hoff v y hy h0).2.1)
  rw [hdom] at hto hto' hli hhd
  simp only [ContinuousLinearEquiv.coe_refl', image_id] at hto hto' hri hhd'
  rw [hdom'] at hto hto' hri hhd'
  obtain ⟨le, -⟩ := exists_lowEquiv hto hto' hli hri (fun x hx => (hhd x hx).1)
    (fun x hx => (hhd' x hx).1) (fun x hx => (hhd x hx).2) hclos fun x hx _ =>
      (hgo x hx).congr (eventually_of_mem (hW.mem_nhds hx) hh)
  exact ⟨le⟩

end Canon.HeegaardFlow
