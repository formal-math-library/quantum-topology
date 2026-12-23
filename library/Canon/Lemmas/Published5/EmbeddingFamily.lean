import Canon.Lemmas.Bordism.Higher.DefiningSubmersion
import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.Lemmas.Published5.BasicNhd
import Canon.Lemmas.Published5.DerivativeLimits
import Canon.Published5.ManifoldContinuity

/-!
# Preimages of submanifolds under families of embeddings

Let `e (b, ·)` be open embeddings of a finite-dimensional real vector space `V` in itself that
depend smoothly on a parameter `b`. The preimages of nearby submanifolds under the embeddings with
nearby parameters are close to one another. The reason is that the point `x` of the preimage under
`e (b₀, ·)` is displaced by little when its image is moved a little and then brought back by the
inverse of `e (b, ·)`.

## Main definitions

* `Published5.IsEmbeddingFamily U e`: the maps `e (b, ·)` with `b` in the open set `U` are such a
  family.

## Main results

* `Published5.IsEmbeddingFamily.contDiffAt_inverse`: the inverse maps are smooth.
* `Published5.IsEmbeddingFamily.exists_preimage_mem_basicNhd`: the preimages are close.
-/

open Filter Function HigherBord Set
open scoped ContDiff Topology

namespace Published5

/-- For the parameters `b` in the open set `U` the maps `e (b, ·)` are open embeddings with smooth
inverses that depend smoothly on the parameter. -/
structure IsEmbeddingFamily {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set B) (e : B × V → V) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ e (U ×ˢ univ)
  injective (b : B) (hb : b ∈ U) : Injective fun v => e (b, v)
  bijective_fderiv (b : B) (hb : b ∈ U) (v : V) : Bijective (fderiv ℝ (fun v => e (b, v)) v)

namespace IsEmbeddingFamily

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {U : Set B} {e : B × V → V} (h : IsEmbeddingFamily U e)

include h

theorem contDiffAt {b : B} (hb : b ∈ U) (v : V) : ContDiffAt ℝ ∞ e (b, v) :=
  h.contDiffOn.contDiffAt ((h.isOpen.prod isOpen_univ).mem_nhds ⟨hb, mem_univ v⟩)

theorem contDiff {b : B} (hb : b ∈ U) : ContDiff ℝ ∞ fun v => e (b, v) :=
  contDiff_iff_contDiffAt.2 fun v =>
    (h.contDiffAt hb v).comp v (contDiffAt_const.prodMk contDiffAt_id)

/-- The derivative of one map of the family as a part of the derivative of the whole. -/
theorem fderiv_eq {b : B} (hb : b ∈ U) (v : V) :
    fderiv ℝ (fun v => e (b, v)) v = (fderiv ℝ e (b, v)).comp (.inr ℝ B V) :=
  (((h.contDiffAt hb v).differentiableAt (by simp)).hasFDerivAt.comp v
    ((hasFDerivAt_const b v).prodMk (hasFDerivAt_id v))).fderiv

/-- The derivatives depend continuously on the parameter, the point and the vector. -/
theorem continuousAt_fderiv_apply {p : B × V × V} (hp : p.1 ∈ U) :
    ContinuousAt (fun p : B × V × V => fderiv ℝ (fun v => e (p.1, v)) p.2.1 p.2.2) p := by
  have h1 : ContinuousAt (fun p : B × V × V => fderiv ℝ e (p.1, p.2.1) (0, p.2.2)) p :=
    ((((h.contDiffAt hp p.2.1).continuousAt_fderiv (by simp)).comp
      (f := fun p : B × V × V => (p.1, p.2.1)) (by fun_prop)).clm_apply (by fun_prop))
  refine h1.congr ?_
  filter_upwards [continuousAt_fst.eventually (h.isOpen.mem_nhds hp)] with q hq
  rw [h.fderiv_eq hq]
  simp

/-- The inverse maps. -/
noncomputable def inverse (e : B × V → V) (z : B × V) : V :=
  invFun (fun v => e (z.1, v)) z.2

theorem inverse_apply {b : B} (hb : b ∈ U) (v : V) : inverse e (b, e (b, v)) = v :=
  leftInverse_invFun (h.injective b hb) v

/-- **The inverse maps are smooth**, and they are defined on an open set. -/
theorem contDiffAt_inverse [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] {b : B} (hb : b ∈ U)
    (v : V) : ContDiffAt ℝ ∞ (inverse e) (b, e (b, v)) ∧
      ∀ᶠ z in 𝓝 (b, e (b, v)), z.1 ∈ U ∧ e (z.1, inverse e z) = z.2 := by
  have : CompleteSpace (B × V) := FiniteDimensional.complete ℝ _
  let E : B × V → B × V := fun z => (z.1, e z)
  have hE : ContDiffAt ℝ ∞ E (b, v) := contDiffAt_fst.prodMk (h.contDiffAt hb v)
  have hd : HasFDerivAt e (fderiv ℝ e (b, v)) (b, v) :=
    ((h.contDiffAt hb v).differentiableAt (by simp)).hasFDerivAt
  have hbij : Bijective ((ContinuousLinearMap.fst ℝ B V).prod (fderiv ℝ e (b, v))) := by
    have hv := h.bijective_fderiv b hb v
    rw [h.fderiv_eq hb] at hv
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun w => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hz
      obtain ⟨a, c⟩ := z
      obtain rfl : a = 0 := h1
      exact Prod.ext rfl ((injective_iff_map_eq_zero _).1 hv.1 c h2)
    · obtain ⟨c, hc⟩ := hv.2 (w.2 - fderiv ℝ e (b, v) (w.1, 0))
      refine ⟨(w.1, c), Prod.ext rfl ?_⟩
      have : ((w.1, c) : B × V) = (w.1, 0) + (0, c) := by simp
      change fderiv ℝ e (b, v) (w.1, c) = w.2
      rw [this, map_add]
      exact add_eq_of_eq_sub' hc
  let E' : (B × V) ≃L[ℝ] B × V := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  have hE' : HasFDerivAt E (E' : B × V →L[ℝ] B × V) (b, v) := hasFDerivAt_fst.prodMk hd
  have hs : (b, v) ∈ (hE.toOpenPartialHomeomorph E hE' (by simp)).source :=
    hE.mem_toOpenPartialHomeomorph_source hE' (by simp)
  have hL := hE.to_localInverse hE' (by simp)
  set L := hE.localInverse hE' (by simp) with hLdef
  have hLE : ∀ᶠ z in 𝓝 (b, e (b, v)), E (L z) = z :=
    eventually_of_mem ((hE.toOpenPartialHomeomorph E hE' (by simp)).open_target.mem_nhds
      ((hE.toOpenPartialHomeomorph E hE' (by simp)).map_source hs)) fun z hz =>
        (hE.toOpenPartialHomeomorph E hE' (by simp)).right_inv hz
  have hU : ∀ᶠ z : B × V in 𝓝 (b, e (b, v)), z.1 ∈ U :=
    continuous_fst.continuousAt.eventually (h.isOpen.mem_nhds hb)
  have hev : ∀ᶠ z in 𝓝 (b, e (b, v)), inverse e z = (L z).2 ∧ e (z.1, inverse e z) = z.2 := by
    filter_upwards [hLE, hU] with z hz hzU
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hz
    change (L z).1 = z.1 at h1
    change e (L z) = z.2 at h2
    have h3 : inverse e z = (L z).2 := by
      conv_lhs => rw [show z = (z.1, e (z.1, (L z).2)) from Prod.ext rfl (by
        rw [← h1, Prod.mk.eta, h2])]
      exact h.inverse_apply hzU _
    refine ⟨h3, ?_⟩
    rw [h3, ← h1, Prod.mk.eta, h2]
  exact ⟨(contDiffAt_snd.comp _ hL).congr_of_eventuallyEq (hev.mono fun z hz => hz.1),
    hU.and (hev.mono fun z hz => hz.2)⟩

end IsEmbeddingFamily

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] {U : Set B} {e : B × V → V}

open IsEmbeddingFamily

/-- **Local displacements.** Moving the points of a submanifold by a small map, between the map
`e (b₀, ·)` and the inverse of the map `e (b, ·)` for `b` near `b₀`, is a small displacement. -/
theorem IsEmbeddingFamily.exists_displacement (h : IsEmbeddingFamily U e) {b₀ : B} (hb₀ : b₀ ∈ U)
    {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) {K : Set V} (hK : IsCompact K) (k : ℕ) {η : ℝ}
    (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b in 𝓝 b₀, ∀ x ∈ K, ∀ g : V → V, ContDiff ℝ ∞ g →
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i g (e (b₀, x))‖ < δ) →
        e (b, inverse e (b, e (b₀, x) + g (e (b₀, x)))) = e (b₀, x) + g (e (b₀, x)) ∧
          ∃ f : V → V, ContDiff ℝ ∞ f ∧
            (∀ᶠ z in 𝓝 x, f z = χ z • (inverse e (b, e (b₀, z) + g (e (b₀, z))) - z)) ∧
              ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ < η := by
  have hφ : ContDiff ℝ ∞ fun v => e (b₀, v) := h.contDiff hb₀
  let O : Set (B × V) := {z | z.1 ∈ U ∧ e (z.1, inverse e z) = z.2}
  have hO : ∀ z ∈ O, ContDiffAt ℝ ∞ (inverse e) z ∧ O ∈ 𝓝 z := fun z hz => by
    have := h.contDiffAt_inverse hz.1 (inverse e z)
    rwa [show (z.1, e (z.1, inverse e z)) = z from Prod.ext rfl hz.2] at this
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun z hz => (hO z hz).2
  have hO₀ : ∀ x, (b₀, e (b₀, x)) ∈ O := fun x => ⟨hb₀, by rw [h.inverse_apply hb₀]⟩
  -- the estimate near one point
  suffices ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b in 𝓝 b₀, ∀ x ∈ K, ∀ u : V → V, ContDiff ℝ ∞ u →
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i u x‖ < δ) → (b, e (b₀, x) + u x) ∈ O ∧
        ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun z => χ z • (inverse e (b, e (b₀, z) + u z) - z)) x‖ < η by
    obtain ⟨δ, hδ, hev⟩ := this
    obtain ⟨δ', hδ', hg⟩ := exists_forall_norm_iteratedFDeriv_comp_lt (Y := V) hφ hK k hδ
    refine ⟨δ', hδ', hev.mono fun b hb x hx g hgs hgδ => ?_⟩
    obtain ⟨h1, h2⟩ := hb x hx (fun z => g (e (b₀, z))) (hgs.comp hφ) (hg x hx g hgs hgδ)
    refine ⟨h1.2, ?_⟩
    have hc : ContDiff ℝ ∞ fun z => (b, e (b₀, z) + g (e (b₀, z))) :=
      contDiff_const.prodMk (hφ.add (hgs.comp hφ))
    obtain ⟨f, hf, W, hW, hxW, -, hfW⟩ := exists_contDiff_eventuallyEq_of_contDiffAt
      (G := fun z => χ z • (inverse e (b, e (b₀, z) + g (e (b₀, z))) - z))
      (hOo.preimage hc.continuous) h1 fun z hz => hχ.contDiffAt.smul
        ((ContDiffAt.comp (f := fun z => (b, e (b₀, z) + g (e (b₀, z)))) z (hO _ hz).1
          hc.contDiffAt).sub contDiffAt_id)
    have hfx := eventually_of_mem (hW.mem_nhds hxW) hfW
    exact ⟨f, hf, hfx, fun i hi => by
      rw [(EventuallyEq.iteratedFDeriv ℝ hfx i).eq_of_nhds]
      exact h2 i hi⟩
  refine hK.induction_on (p := fun S => ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b in 𝓝 b₀, ∀ x ∈ S, ∀ u : V → V,
    ContDiff ℝ ∞ u → (∀ i ≤ k, ‖iteratedFDeriv ℝ i u x‖ < δ) → (b, e (b₀, x) + u x) ∈ O ∧
      ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun z => χ z • (inverse e (b, e (b₀, z) + u z) - z)) x‖ < η)
    ⟨1, one_pos, .of_forall fun _ _ hx => hx.elim⟩
    (fun S T hST ⟨δ, hδ, hev⟩ => ⟨δ, hδ, hev.mono fun b hb x hx => hb x (hST hx)⟩)
    (fun S T ⟨δ, hδ, hev⟩ ⟨δ', hδ', hev'⟩ => ⟨min δ δ', lt_min hδ hδ', ?_⟩) fun x₀ _ => ?_
  · filter_upwards [hev, hev'] with b hb hb' x hx u hu huδ
    exact hx.elim (fun hx => hb x hx u hu fun i hi => (huδ i hi).trans_le (min_le_left _ _))
      fun hx => hb' x hx u hu fun i hi => (huδ i hi).trans_le (min_le_right _ _)
  · let F : B × V × V → V := fun p => χ p.2.1 • (inverse e (p.1, e (b₀, p.2.1) + p.2.2) - p.2.1)
    have hin : ContDiff ℝ ∞ fun p : B × V × V => (p.1, e (b₀, p.2.1) + p.2.2) :=
      contDiff_fst.prodMk ((hφ.comp contDiff_snd.fst).add contDiff_snd.snd)
    have h0 : (b₀, e (b₀, x₀) + (0 : V)) ∈ O := by
      rw [add_zero]
      exact hO₀ x₀
    have hF : ContDiffAt ℝ ∞ F (b₀, x₀, 0) :=
      (hχ.comp contDiff_snd.fst).contDiffAt.smul ((ContDiffAt.comp
        (f := fun p : B × V × V => (p.1, e (b₀, p.2.1) + p.2.2)) (b₀, x₀, (0 : V)) (hO _ h0).1
          hin.contDiffAt).sub contDiff_snd.fst.contDiffAt)
    obtain ⟨δ, hδ, hFδ⟩ := exists_forall_norm_iteratedFDeriv_lt hF (.of_forall fun z => by
      simp only [F, add_zero, h.inverse_apply hb₀, sub_self, smul_zero]) k hη
    obtain ⟨δ', hδ', hO'⟩ := Metric.eventually_nhds_iff.1
      ((hin.continuous.continuousAt (x := (b₀, x₀, (0 : V)))).eventually_mem (hO _ h0).2)
    refine ⟨Metric.ball x₀ (min δ δ'), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x₀
      (lt_min hδ hδ')), min δ δ', lt_min hδ hδ', ?_⟩
    filter_upwards [Metric.ball_mem_nhds b₀ (lt_min hδ hδ')] with b hb x hx u hu huδ
    refine ⟨hO' (y := (b, x, u x)) ?_, hFδ b x ((Metric.mem_ball.1 hb).trans_le (min_le_left _ _))
      ((Metric.mem_ball.1 hx).trans_le (min_le_left _ _)) u (hu.contDiffAt.of_le (mod_cast le_top))
        fun i hi => (huδ i hi).trans_le (min_le_left _ _)⟩
    have hu0 := huδ 0 (Nat.zero_le k)
    rw [norm_iteratedFDeriv_zero] at hu0
    simp only [Prod.dist_eq, dist_zero_right]
    exact max_lt ((Metric.mem_ball.1 hb).trans_le (min_le_right _ _)) (max_lt
      ((Metric.mem_ball.1 hx).trans_le (min_le_right _ _)) (hu0.trans_le (min_le_right _ _)))

omit [FiniteDimensional ℝ B] in
/-- **Small displacements.** Displacing the points of a closed submanifold by a small map that
vanishes far away is an embedding. -/
theorem exists_isEmbeddingInto_add {d : ℕ} {M : Set V} (hM : IsSubmanifold d M) (hMc : IsClosed M)
    (R : ℝ) : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ≤ η₀, ∀ Φ : V → V, (∀ x, R ≤ ‖x‖ → Φ x = 0) →
      (∀ x ∈ M, ∃ f : V → V, ContDiff ℝ ∞ f ∧ Φ =ᶠ[𝓝[M] x] f ∧
        ∀ i ≤ 1, ‖iteratedFDeriv ℝ i f x‖ ≤ η) → IsEmbeddingInto M univ fun x => x + Φ x := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨C, hC0, hC⟩ := exists_lipschitz hM
    ((isCompact_closedBall (0 : V) (R + 1)).inter_left hMc) inter_subset_left
  refine ⟨min (1 / 2) (1 / (2 * (C + 1))), by positivity, fun η hη Φ hfar hloc => ?_⟩
  have hη1 : η ≤ 1 / 2 := hη.trans (min_le_left _ _)
  have hη2 : C * η ≤ 1 / 2 := by
    calc _ ≤ C * (1 / (2 * (C + 1))) := by
          gcongr
          exact hη.trans (min_le_right _ _)
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
        linarith
  have hsmall : IsSmallAlong M η Φ := fun x hx => by
    obtain ⟨f, hf, hΦf, hb⟩ := hloc x hx
    refine ⟨?_, f, hf.differentiable (by simp) x, hΦf, ?_⟩
    · rw [hΦf.self_of_nhdsWithin hx, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact hb 0 (by omega)
    · rw [← norm_iteratedFDeriv_one]
      exact hb 1 le_rfl
  have hlip₀ : ∀ x x' : M, ‖(x : V)‖ ≤ R + 1 → ‖Φ x - Φ x'‖ ≤ 1 / 2 * ‖(x : V) - x'‖ :=
    fun x x' hxR => by
      by_cases hxR' : ‖(x' : V)‖ ≤ R + 1
      · refine (hC η Φ hsmall x ⟨x.2, mem_closedBall_zero_iff.2 hxR⟩ x'
          ⟨x'.2, mem_closedBall_zero_iff.2 hxR'⟩).trans ?_
        gcongr
      · rw [hfar x' (by linarith), sub_zero]
        by_cases h2 : R ≤ ‖(x : V)‖
        · rw [hfar x h2, norm_zero]
          positivity
        · have h3 := norm_sub_norm_le (x' : V) x
          rw [norm_sub_rev] at h3
          linarith [(hsmall x x.2).1]
  have hlip : ∀ x x' : M, ‖Φ x - Φ x'‖ ≤ 1 / 2 * ‖(x : V) - x'‖ := fun x x' => by
    by_cases hxR : ‖(x : V)‖ ≤ R + 1
    · exact hlip₀ x x' hxR
    by_cases hxR' : ‖(x' : V)‖ ≤ R + 1
    · rw [norm_sub_rev, norm_sub_rev (x : V)]
      exact hlip₀ x' x hxR'
    · rw [hfar x (by linarith), hfar x' (by linarith), sub_zero, norm_zero]
      positivity
  refine ⟨isEmbedding_add Topology.IsEmbedding.subtypeVal hlip, subset_univ _, fun x => ?_⟩
  obtain ⟨f, hf, hΦf, hb⟩ := hloc x x.2
  refine ⟨fun z => z + f z, contDiff_id.add hf, ?_, fun v _ hv => ?_⟩
  · exact ((eventually_nhds_subtype_iff M x fun z => Φ z = f z).2 hΦf).mono
      fun z hz => congrArg ((z : V) + ·) hz.symm
  · have hd : HasFDerivAt (fun z => z + f z) (.id ℝ V + fderiv ℝ f x) (x : V) :=
      (hasFDerivAt_id _).add (hf.differentiable (by simp) _).hasFDerivAt
    rw [hd.fderiv] at hv
    have h1 : v = -fderiv ℝ f x v := eq_neg_of_add_eq_zero_left hv
    have h2 : ‖fderiv ℝ f (x : V)‖ ≤ 1 / 2 := by
      rw [← norm_iteratedFDeriv_one]
      exact (hb 1 le_rfl).trans hη1
    have h3 : ‖v‖ ≤ 1 / 2 * ‖v‖ := by
      calc _ = ‖fderiv ℝ f (x : V) v‖ := by conv_lhs => rw [h1, norm_neg]
        _ ≤ _ := (fderiv ℝ f (x : V)).le_of_opNorm_le h2 v
    exact norm_le_zero_iff.1 (by linarith [norm_nonneg v])

/-- The points close to the images of a closed ball are images of points of a larger ball. -/
theorem IsEmbeddingFamily.exists_mem_ball (h : IsEmbeddingFamily U e) {b : B} (hb : b ∈ U)
    (R : ℝ) : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.closedBall (0 : V) R, ∀ y, dist y (e (b, z)) < r →
      ∃ x ∈ Metric.ball (0 : V) (R + 1), e (b, x) = y := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have himg : (fun v => e (b, v)) '' Metric.closedBall 0 R ⊆
      interior ((fun v => e (b, v)) '' Metric.ball 0 (R + 1)) := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨h1, h2⟩ := h.contDiffAt_inverse hb v
    have hc : Tendsto (fun y : V => (b, y)) (𝓝 (e (b, v))) (𝓝 (b, e (b, v))) :=
      (Continuous.prodMk_right b).tendsto _
    have h3 : Tendsto (fun y => inverse e (b, y)) (𝓝 (e (b, v))) (𝓝 v) := by
      have := h1.continuousAt.tendsto.comp hc
      rwa [h.inverse_apply hb] at this
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hc.eventually h2, h3.eventually (Metric.isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball (by linarith : R < R + 1) hv))] with y hy hy'
    exact ⟨_, hy', hy.2⟩
  obtain ⟨r, hr, hrφ⟩ := ((isCompact_closedBall (0 : V) R).image
    (h.contDiff hb).continuous).exists_thickening_subset_open isOpen_interior himg
  refine ⟨r, hr, fun z hz y hy => ?_⟩
  have := interior_subset (hrφ (Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hz, hy⟩))
  exact this

/-- For parameters `b` near `b₀` and submanifolds `N` near `M` the preimage of `N` under the map
`e (b, ·)` lies in a given basic neighbourhood of the preimage of `M` under `e (b₀, ·)`. -/
theorem IsEmbeddingFamily.exists_preimage_mem_basicNhd {d : ℕ} (h : IsEmbeddingFamily U e) {b₀ : B}
    (hb₀ : b₀ ∈ U) (M : ClosedSubmanifold (univ : Set V) d)
    {M' : ClosedSubmanifold (univ : Set V) d} (hM' : M'.1 = (fun v => e (b₀, v)) ⁻¹' M.1)
    {K : Set V} (hK : IsCompact K) (k : ℕ) {ε : M'.1 → ℝ} (hεc : Continuous ε)
    (hε : ∀ x, 0 < ε x) : ∃ (K' : Set V) (δ : ℝ), IsCompact K' ∧ 0 < δ ∧
      ∀ᶠ b in 𝓝 b₀, ∀ N ∈ M.basicNhd K' (k + 1) fun _ => δ, ∀ N' : ClosedSubmanifold univ d,
        N'.1 = (fun v => e (b, v)) ⁻¹' N.1 → N' ∈ M'.basicNhd K k ε := by
  classical
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨M', hM'U, hM'c, hM's⟩ := M'
  obtain rfl : M' = (fun v => e (b₀, v)) ⁻¹' M.1 := hM'
  set φ : V → V := fun v => e (b₀, v) with hφdef
  have hφ : ContDiff ℝ ∞ φ := h.contDiff hb₀
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : V)
  let χ : ContDiffBump (0 : V) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hMc : IsClosed (φ ⁻¹' M.1) := closure_subset_iff_isClosed.1 (by simpa using hM'c)
  obtain ⟨m, hm, hmε⟩ := (hMc.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall (0 : V) (R + 3))).exists_forall_le' hεc.continuousOn fun y _ => hε y
  obtain ⟨η₀, hη₀, hemb⟩ := exists_isEmbeddingInto_add hM's hMc (R + 2)
  -- the size of the displacements
  obtain ⟨η, hη, hη0, hη1, hηm⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ η ≤ 1 ∧ η ≤ m :=
    ⟨min η₀ (min 1 m), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨δ, hδ, hev⟩ := h.exists_displacement hb₀ χ.contDiff
    (isCompact_closedBall (0 : V) (R + 3)) (k + 1) hη
  obtain ⟨r, hr, hrφ⟩ := h.exists_mem_ball hb₀ R
  have hnear : ∀ᶠ b in 𝓝 b₀, ∀ z ∈ Metric.closedBall (0 : V) R,
      dist (e (b, z)) (φ z) < min (r / 2) 1 :=
    (isCompact_closedBall (0 : V) R).eventually_forall_of_forall_eventually
      (P := fun b z => dist (e (b, z)) (φ z) < min (r / 2) 1) fun z _ => by
        have h1 : ContinuousAt (fun p : B × V => dist (e p) (φ p.2)) (b₀, z) :=
          (h.contDiffAt hb₀ z).continuousAt.dist (hφ.continuous.continuousAt.comp continuousAt_snd)
        exact h1.eventually_lt continuousAt_const (by simp [φ, hr])
  refine ⟨Metric.cthickening 1 (φ '' Metric.closedBall 0 R), min δ (r / 2),
    ((isCompact_closedBall (0 : V) R).image hφ.continuous).cthickening, by positivity, ?_⟩
  filter_upwards [hev, hnear, h.isOpen.mem_nhds hb₀] with b hb hbn hbU
  rintro N ⟨j, -, hjn, hNj⟩ ⟨N', hN'⟩ hNN'
  obtain rfl : N' = (fun v => e (b, v)) ⁻¹' N.1 := hNN'
  -- the displacement
  let Φ : V → V := fun x =>
    if hx : φ x ∈ M.1 then χ x • (inverse e (b, j ⟨φ x, hx⟩) - x) else 0
  have hΦ : ∀ x (hx : φ x ∈ M.1), Φ x = χ x • (inverse e (b, j ⟨φ x, hx⟩) - x) :=
    fun x hx => dif_pos hx
  have hfar : ∀ x, R + 2 ≤ ‖x‖ → Φ x = 0 := fun x hx => by
    have : χ x = 0 := χ.zero_of_le_dist (by rwa [dist_zero_right])
    simp only [Φ, this, zero_smul, dite_eq_ite, ite_self]
  have hloc : ∀ x, φ x ∈ M.1 → ∃ f : V → V, ContDiff ℝ ∞ f ∧ Φ =ᶠ[𝓝[φ ⁻¹' M.1] x] f ∧
      (∀ i ≤ k + 1, ‖iteratedFDeriv ℝ i f x‖ < η) ∧
        (R + 3 < ‖x‖ → ∀ i, iteratedFDeriv ℝ i f x = 0) := fun x hx => by
    by_cases hxR : ‖x‖ ≤ R + 3
    · obtain ⟨g, hg, hgj, hgb⟩ := hjn ⟨φ x, hx⟩
      obtain ⟨-, f, hf, hfx, hfb⟩ := hb x (mem_closedBall_zero_iff.2 hxR) g hg fun i hi =>
        (hgb i hi).trans_le (min_le_left _ _)
      refine ⟨f, hf, ?_, hfb, fun hx => (hx.not_ge hxR).elim⟩
      rw [nhds_subtype_eq_comap, eventually_comap] at hgj
      refine eventually_nhdsWithin_iff.2 ?_
      filter_upwards [hfx, hφ.continuous.continuousAt.eventually hgj] with z hz hgz hzM
      rw [hz, hΦ z hzM]
      have := hgz ⟨φ z, hzM⟩ rfl
      rw [show e (b₀, z) + g (e (b₀, z)) = j ⟨φ z, hzM⟩ by
        rw [show g (e (b₀, z)) = _ from this]
        exact add_sub_cancel _ _]
    · refine ⟨fun _ => 0, contDiff_const, nhdsWithin_le_nhds ?_,
        fun i _ => by simpa [iteratedFDeriv_fun_zero] using hη,
        fun _ i => by simp [iteratedFDeriv_fun_zero]⟩
      exact (continuous_norm.continuousAt.eventually (lt_mem_nhds (show R + 2 < ‖x‖ by
        linarith))).mono fun z hz => hfar z (le_of_lt hz)
  refine ⟨fun x => x + Φ x, hemb η hη0 Φ hfar fun x hx => ?_, fun x => ?_, ?_⟩
  · obtain ⟨f, hf, hΦf, hb, -⟩ := hloc x hx
    exact ⟨f, hf, hΦf, fun i hi => (hb i (by omega)).le⟩
  · obtain ⟨f, hf, hΦf, hb, hb'⟩ := hloc x x.2
    refine ⟨f, hf, ((eventually_nhds_subtype_iff (φ ⁻¹' M.1) x fun z => Φ z = f z).2 hΦf).mono
      fun z hz => by rw [add_sub_cancel_left, hz], fun i hi => ?_⟩
    by_cases hxR : ‖(x : V)‖ ≤ R + 3
    · exact (hb i (by omega)).trans_le (hηm.trans (hmε x (mem_closedBall_zero_iff.2 hxR)))
    · rw [hb' (not_le.1 hxR), norm_zero]
      exact hε x
  · have hone : ∀ x, ‖x‖ ≤ R + 1 → χ x = 1 := fun x hx =>
      χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx)
    have hmem : ∀ z ∈ K, e (b, z) ∈ Metric.cthickening 1 (φ '' Metric.closedBall 0 R) := fun z hz =>
      Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem φ (hKR hz))
        ((hbn z (hKR hz)).le.trans (min_le_right _ _))
    ext z
    constructor
    · rintro ⟨hzN, hzK⟩
      obtain ⟨⟨y, hy⟩, -⟩ := hNj.subset ⟨hzN, hmem z hzK⟩
      have hyj : dist (y : V) (j y) < r / 2 := by
        obtain ⟨g, -, hgj, hb⟩ := hjn y
        have h1 := hb 0 (by omega)
        rw [norm_iteratedFDeriv_zero, hgj.self_of_nhds, ← dist_eq_norm, dist_comm] at h1
        exact h1.trans_le (min_le_right _ _)
      have hyφ : dist (y : V) (φ z) < r := by
        have := dist_triangle (y : V) (j y) (φ z)
        rw [hy] at this hyj
        linarith [(hbn z (hKR hzK)).trans_le (min_le_left _ _)]
      obtain ⟨x, hx, hxy⟩ := hrφ z (hKR hzK) y hyφ
      have hxM : φ x ∈ M.1 := (congrArg (· ∈ M.1) hxy).mpr y.2
      refine ⟨⟨⟨x, hxM⟩, ?_⟩, hzK⟩
      change x + Φ x = z
      rw [hΦ x hxM, hone x (mem_ball_zero_iff.1 hx).le, one_smul, add_sub_cancel,
        show (⟨φ x, hxM⟩ : M.1) = y from Subtype.ext hxy, hy, h.inverse_apply hbU]
    · rintro ⟨⟨⟨x, hx⟩, rfl⟩, hzK⟩
      change φ x ∈ M.1 at hx
      change x + Φ x ∈ K at hzK
      refine ⟨?_, hzK⟩
      have hΦη : ‖Φ x‖ ≤ 1 := by
        obtain ⟨f, -, hΦf, hb, -⟩ := hloc x hx
        rw [hΦf.self_of_nhdsWithin hx, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
        exact (hb 0 (by omega)).le.trans hη1
      have hxR : ‖x‖ ≤ R + 1 := by
        have h2 := norm_sub_norm_le x (-Φ x)
        rw [sub_neg_eq_add, norm_neg] at h2
        linarith [mem_closedBall_zero_iff.1 (hKR hzK)]
      obtain ⟨g, hg, hgj, hgb⟩ := hjn ⟨φ x, hx⟩
      have he := (hb x (mem_closedBall_zero_iff.2 (by linarith)) g hg fun i hi =>
        (hgb i hi).trans_le (min_le_left _ _)).1
      have hgx : e (b₀, x) + g (e (b₀, x)) = j ⟨φ x, hx⟩ := by
        rw [show g (e (b₀, x)) = _ from hgj.self_of_nhds]
        exact add_sub_cancel _ _
      rw [hgx] at he
      have hj : e (b, x + Φ x) = j ⟨φ x, hx⟩ := by
        rw [hΦ x hx, hone x hxR, one_smul, add_sub_cancel, he]
      change e (b, x + Φ x) ∈ N.1
      exact (hNj.symm.subset ⟨⟨⟨φ x, hx⟩, hj.symm⟩, hmem _ hzK⟩).1

end Published5
