import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Conjugate
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Twisting a flow in the product swept out by a hypersurface

A flow is given with an injective local diffeomorphism `C` of the product of a manifold and the
line on which it is the translation. An isotopy of the manifold from the identity with compact
support twists the product between two heights, and the translation read in the twisted product
extends by the old flow to a flow, with the old field off the twisted slab.

## Main definitions

* `productTwist Φ hΦ hΦ' r r'`: the twist of the product between the heights `r` and `r'`;
* `twistedTranslation φ C T`: the new flow as a function.

## Main results

* `IsFlowOf.exists_twist`: the twisted flow, its behaviour on the product and its field elsewhere.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {m n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin m)) S]
  {Φ : ℝ → (S ≃ₘ⟮𝓡 m, 𝓡 m⟯ S)} {r r' : ℝ}

section TwistMap

variable (Φ) (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ fun p : ℝ × S => Φ p.1 p.2)
  (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ fun p : ℝ × S => (Φ p.1).symm p.2)

/-- The product twisted between the heights `r` and `r'`: at height `t` by the inverse of the
isotopy at the time to which `t` has got between them. -/
def productTwist (r r' : ℝ) : (S × ℝ) ≃ₘ⟮(𝓡 m).prod 𝓘(ℝ), (𝓡 m).prod 𝓘(ℝ)⟯ (S × ℝ) where
  toFun z := ((Φ (smoothTransition ((z.2 - r) / (r' - r)))).symm z.1, z.2)
  invFun z := (Φ (smoothTransition ((z.2 - r) / (r' - r))) z.1, z.2)
  left_inv z := by simp
  right_inv z := by simp
  contMDiff_toFun :=
    (hΦ'.comp (((smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (r' - r))).contMDiff.comp contMDiff_snd).prodMk
        contMDiff_fst)).prodMk contMDiff_snd
  contMDiff_invFun :=
    (hΦ.comp (((smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (r' - r))).contMDiff.comp contMDiff_snd).prodMk
        contMDiff_fst)).prodMk contMDiff_snd

variable {Φ} {hΦ hΦ'}

/-- The twist at a point. -/
theorem productTwist_apply (z : S × ℝ) : productTwist Φ hΦ hΦ' r r' z =
    ((Φ (smoothTransition ((z.2 - r) / (r' - r)))).symm z.1, z.2) := rfl

/-- Below the lower height nothing is twisted. -/
theorem productTwist_of_le (hr : r < r') (h0 : ∀ q, Φ 0 q = q) {z : S × ℝ} (hz : z.2 ≤ r) :
    productTwist Φ hΦ hΦ' r r' z = z := by
  rw [productTwist_apply, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  refine Prod.ext ?_ rfl
  conv_lhs => rw [← h0 z.1]
  exact (Φ 0).symm_apply_apply z.1

/-- Above the upper height the twist is the inverse of the end of the isotopy. -/
theorem productTwist_of_ge (hr : r < r') {z : S × ℝ} (hz : r' ≤ z.2) :
    productTwist Φ hΦ hΦ' r r' z = ((Φ 1).symm z.1, z.2) := by
  rw [productTwist_apply, smoothTransition.one_of_one_le]
  rw [le_div_iff₀ (sub_pos.2 hr)]
  linarith

end TwistMap

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X] {φ : ℝ → X → X} {V : X → EuclideanSpace ℝ (Fin n)} {C : S × ℝ → X}
  [Nonempty S]

open scoped Classical in
/-- The translation read in the twisted product `C ∘ T`, extended by the flow `φ`. -/
def twistedTranslation (φ : ℝ → X → X) (C : S × ℝ → X)
    (T : (S × ℝ) ≃ₘ⟮(𝓡 m).prod 𝓘(ℝ), (𝓡 m).prod 𝓘(ℝ)⟯ (S × ℝ)) (t : ℝ) (x : X) : X :=
  if x ∈ range C then C (T ((T.symm (invFun C x)).1, t + (T.symm (invFun C x)).2)) else φ t x

section Twisted

variable {hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ fun p : ℝ × S => Φ p.1 p.2}
  {hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ fun p : ℝ × S => (Φ p.1).symm p.2}

variable (hinj : Injective C) (hflow : ∀ p s t, φ t (C (p, s)) = C (p, t + s))

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] in
include hinj in
/-- The twisted translation in the twisted product. -/
theorem twistedTranslation_apply (p : S) (s t : ℝ) :
    twistedTranslation φ C (productTwist Φ hΦ hΦ' r r') t (C (productTwist Φ hΦ hΦ' r r' (p, s))) =
      C ((productTwist Φ hΦ hΦ' r r') (p, t + s)) := by
  rw [twistedTranslation, if_pos (mem_range_self _), leftInverse_invFun hinj]
  simp

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] in
/-- Off the product the twisted translation is the flow. -/
theorem twistedTranslation_of_notMem {x : X} (hx : x ∉ range C) (t : ℝ) :
    twistedTranslation φ C (productTwist Φ hΦ hΦ' r r') t x = φ t x :=
  if_neg hx

variable {K : Set S} (hfix : ∀ t, ∀ p ∉ K, Φ t p = p)

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] in
include hinj hflow hfix in
/-- Along an orbit segment outside the twisted slab the twisted translation is the flow. -/
theorem twistedTranslation_eq_flow (hr : r < r') {x : X} {t : ℝ}
    (h : ∀ u ∈ uIcc 0 t, φ u x ∉ C '' (K ×ˢ Icc r r')) :
    twistedTranslation φ C (productTwist Φ hΦ hΦ' r r') t x = φ t x := by
  by_cases hx : x ∈ range C
  swap
  · exact twistedTranslation_of_notMem hx t
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨p, s, rfl⟩ : ∃ p s, (productTwist Φ hΦ hΦ' r r') (p, s) = z :=
        ⟨_, _, (productTwist Φ hΦ hΦ' r r').apply_symm_apply z⟩
  rw [twistedTranslation_apply hinj, productTwist_apply (p, s), hflow]
  by_cases hp : p ∈ K
  swap
  · have e : ∀ a, (Φ a).symm p = p := fun a => (Φ a).symm_apply_eq.2 (hfix a p hp).symm
    simp [productTwist_apply, e]
  have hout : ∀ u ∈ uIcc 0 t, u + s ∉ Icc r r' := fun u hu hus => h u hu <| by
    rw [productTwist_apply (p, s), hflow]
    refine mem_image_of_mem C ⟨?_, hus⟩
    by_contra hn
    have e := hfix (smoothTransition ((s - r) / (r' - r))) _ hn
    rw [(Φ _).apply_symm_apply] at e
    exact hn (e ▸ hp)
  have hside : (s < r ∧ t + s < r) ∨ (r' < s ∧ r' < t + s) := by
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hout
      rcases lt_or_ge s r with hs | hs
      · refine Or.inl ⟨hs, lt_of_not_ge fun hn => hout (r - s) ⟨by linarith, by linarith⟩ ?_⟩
        exact ⟨by linarith, by linarith⟩
      · have h1 : r' < s :=
          lt_of_not_ge fun hn => hout 0 ⟨le_rfl, ht⟩ ⟨by linarith, by linarith⟩
        exact Or.inr ⟨h1, by linarith⟩
    · rw [uIcc_of_ge ht] at hout
      rcases lt_or_ge s r with hs | hs
      · exact Or.inl ⟨hs, by linarith⟩
      · have h1 : r' < s :=
          lt_of_not_ge fun hn => hout 0 ⟨ht, le_rfl⟩ ⟨by linarith, by linarith⟩
        refine Or.inr ⟨h1, lt_of_not_ge fun hn => hout (r' - s) ⟨by linarith, by linarith⟩ ?_⟩
        exact ⟨by linarith, by linarith⟩
  suffices he : smoothTransition ((t + s - r) / (r' - r)) = smoothTransition ((s - r) / (r' - r)) by
    rw [productTwist_apply, he]
  rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  · rw [smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.2 hr)).2 (by linarith)),
      smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.2 hr)).2 (by linarith))]

variable [T2Space X] (hφ : IsFlowOf φ V) (hK : IsCompact K)
  (hC : IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ)) (𝓡 n) ∞ C)

omit [T2Space X] [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [Nonempty S] in
include hflow hφ in
/-- The product is invariant. -/
theorem IsFlowOf.flow_mem_range_product_iff {x : X} (t : ℝ) :
    φ t x ∈ range C ↔ x ∈ range C := by
  refine ⟨fun ⟨z, hz⟩ => ⟨(z.1, -t + z.2), ?_⟩, fun ⟨z, hz⟩ => ⟨(z.1, t + z.2), ?_⟩⟩
  · rw [← hflow, Prod.mk.eta, hz, hφ.neg_apply]
  · rw [← hflow, Prod.mk.eta, hz]

include hinj hflow hfix hK hC hφ in
/-- The twisted translation is smooth. -/
theorem contMDiff_twistedTranslation (hr : r < r') :
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
      fun q : ℝ × X => twistedTranslation φ C (productTwist Φ hΦ hΦ' r r') q.1 q.2 := by
  rintro ⟨t, x⟩
  by_cases hx : x ∈ range C
  · have hi : ContMDiffAt (𝓡 n) ((𝓡 m).prod 𝓘(ℝ)) ∞
        (fun y => (productTwist Φ hΦ hΦ' r r').symm (invFun C y)) x :=
      (productTwist Φ hΦ hΦ' r r').symm.contMDiff.contMDiffAt.comp x
        ((hC.toPartialDiffeomorphOfInjective hinj).contMDiffOn_invFun.contMDiffAt
          (hC.isOpen_range.mem_nhds hx))
    have hi₂ := hi.comp (t, x) (contMDiffAt_snd (I := 𝓘(ℝ)) (J := 𝓡 n))
    refine ((hC.contMDiff.comp (productTwist Φ hΦ hΦ' r r').contMDiff).contMDiffAt.comp _
      (hi₂.fst.prodMk (contMDiffAt_fst.add hi₂.snd))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (x := (t, x))
      (hC.isOpen_range.mem_nhds hx)] with q hq
    exact if_pos hq
  · have hKo := ((hK.prod (isCompact_Icc (a := r) (b := r'))).image
      hC.contMDiff.continuous).isClosed.isOpen_compl
    have hc : Continuous fun q : (ℝ × X) × ℝ => φ q.2 q.1.2 :=
      hφ.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    have hev : ∀ᶠ q : ℝ × X in 𝓝 (t, x), ∀ u ∈ Icc (-(|t| + 1)) (|t| + 1),
        φ u q.2 ∈ (C '' (K ×ˢ Icc r r'))ᶜ :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun u _ =>
        hc.continuousAt.preimage_mem_nhds (hKo.mem_nhds fun hm =>
          hx ((hφ.flow_mem_range_product_iff hflow u).1 (image_subset_range _ _ hm)))
    refine hφ.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hev, continuousAt_fst.preimage_mem_nhds (x := (t, x))
      (Ioo_mem_nhds (sub_one_lt t) (lt_add_one t))] with q hq (hq' : q.1 ∈ Ioo (t - 1) (t + 1))
    refine twistedTranslation_eq_flow hinj hflow hfix hr fun u hu => hq u ?_
    obtain ⟨hu₁, hu₂⟩ := hu
    have := abs_nonneg t
    constructor
    · refine le_trans (le_min (by linarith) ?_) hu₁
      linarith [neg_abs_le t, hq'.1]
    · refine hu₂.trans (max_le (by linarith) ?_)
      linarith [le_abs_self t, hq'.2]

include hinj hflow hfix hK hC hφ in
/-- A flow which translates a product is twisted in it by an isotopy: the new flow translates the
twisted product, agrees with the old one along orbit segments off the twisted slab, and has the
old field there. -/
theorem IsFlowOf.exists_twist (hr : r < r') :
    ∃ (V' : X → EuclideanSpace ℝ (Fin n)) (φ' : ℝ → X → X),
      IsFlowOf φ' V' ∧
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V' x⟩ : TangentBundle (𝓡 n) X)) ∧
      (∀ p s t, φ' t (C ((productTwist Φ hΦ hΦ' r r') (p, s))) =
        C ((productTwist Φ hΦ hΦ' r r') (p, t + s))) ∧
      (∀ x ∉ C '' (K ×ˢ Icc r r'), V' x = V x) ∧
      ∀ x t, (∀ u ∈ uIcc 0 t, φ u x ∉ C '' (K ×ˢ Icc r r')) → φ' t x = φ t x := by
  set ψ := twistedTranslation φ C (productTwist Φ hΦ hΦ' r r')
  have hz : ∀ x, ψ 0 x = x := fun x => by
    by_cases hx : x ∈ range C
    · obtain ⟨z, rfl⟩ := hx
      obtain ⟨p, s, rfl⟩ : ∃ p s, (productTwist Φ hΦ hΦ' r r') (p, s) = z :=
        ⟨_, _, (productTwist Φ hΦ hΦ' r r').apply_symm_apply z⟩
      rw [show ψ 0 _ = _ from twistedTranslation_apply hinj p s 0, zero_add]
    · rw [show ψ 0 x = _ from twistedTranslation_of_notMem hx 0, hφ.map_zero]
  have hadd : ∀ s t x, ψ (s + t) x = ψ s (ψ t x) := fun s t x => by
    by_cases hx : x ∈ range C
    · obtain ⟨z, rfl⟩ := hx
      obtain ⟨p, u, rfl⟩ : ∃ p u, (productTwist Φ hΦ hΦ' r r') (p, u) = z :=
        ⟨_, _, (productTwist Φ hΦ hΦ' r r').apply_symm_apply z⟩
      simp only [ψ, twistedTranslation_apply hinj, add_assoc]
    · simp only [ψ, twistedTranslation_of_notMem hx,
        twistedTranslation_of_notMem (mt (hφ.flow_mem_range_product_iff hflow t).1 hx), hφ.map_add]
  have hs := contMDiff_twistedTranslation (Φ := Φ) (hΦ := hΦ) (hΦ' := hΦ') hinj hflow hfix hφ hK
    hC hr
  have hF : IsFlowOf ψ (GraphSplitting.velocity (n := n) ψ) :=
    GraphSplitting.isFlowOf_velocity hs hz hadd
  have hclosed := ((hK.prod (isCompact_Icc (a := r) (b := r'))).image
    hC.contMDiff.continuous).isClosed
  refine ⟨_, ψ, hF, GraphSplitting.contMDiff_velocity hs hz,
    fun p s t => twistedTranslation_apply hinj p s t, fun x hx => ?_,
    fun x t h => twistedTranslation_eq_flow hinj hflow hfix hr h⟩
  refine GraphSplitting.field_eq_of_eventuallyEq hF hφ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
      (x := (0 : ℝ)) |>.preimage_mem_nhds
      (hclosed.isOpen_compl.mem_nhds (show φ 0 x ∉ _ by rwa [hφ.map_zero])))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  refine twistedTranslation_eq_flow hinj hflow hfix hr fun u hu => hball ?_
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht ⊢
  refine lt_of_le_of_lt ?_ ht
  rcases le_total 0 t with h | h
  · rw [uIcc_of_le h] at hu
    rw [abs_of_nonneg hu.1, abs_of_nonneg h]
    exact hu.2
  · rw [uIcc_of_ge h] at hu
    rw [abs_of_nonpos hu.2, abs_of_nonpos h]
    linarith [hu.1]

end Twisted

end Canon

end
