import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Scale
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Moving curves off a ball with controlled tracks

In a three-manifold a compact set covered by curves, for instance finitely many circles, is carried
off a closed coordinate ball, finitely many continuously differentiable segments and finitely many
points by an isotopy: first by a dilation of the coordinate ball about a centre in general position,
then by a motion supported off the ball. The dilation moves points along rays from the centre, so
the tracks of the given points under the inverse isotopy lie on segments that meet only at the
centre and miss the set, before it is moved and after.

## Main results

* `Canon.exists_radial_isotopy_disjoint`: the isotopy off a ball, segments and points;
* `Canon.exists_radial_centre`: a centre in general position.
-/

noncomputable section

open Set Filter Function Metric Module Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {e : EuclideanSpace ℝ (Fin 3) → M}

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- In a coordinate ball the lines through one of countably many points and a point of countably
many curves, and those through two of the points, miss a point of each non-empty open set. -/
theorem exists_radial_centre (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e) (hemb : IsOpenEmbedding e)
    {κ : Type*} [Countable κ] {γ : κ → ℝ → M} {S : κ → Set ℝ} (hS : ∀ i, Convex ℝ (S i))
    (hγ : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (γ i) (S i)) {Q : Set E3} (hQ : Q.Countable)
    {U : Set E3} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ c ∈ U, ∀ q ∈ Q,
      (∀ x i, e x ∈ γ i '' S i → ∀ s : ℝ, c ≠ q + s • (x - q)) ∧
        ∀ q' ∈ Q, ∀ s : ℝ, c ≠ q + s • (q' - q) := by
  have := hQ.to_subtype
  let f : κ × Q → ℝ × ℝ → E3 := fun a p =>
    a.2.1 + p.2 • (invFun e (γ a.1 p.1) - a.2.1)
  let s : κ × Q → Set (ℝ × ℝ) := fun a => {p | p.1 ∈ S a.1 ∧ γ a.1 p.1 ∈ range e}
  let l : Q × Q → ℝ → E3 := fun a t => a.1.1 + t • (a.2.1 - a.1.1)
  have hf : ∀ a, dimH (f a '' s a) ≤ 2 := fun a => by
    refine (dimH_image_le_of_locally_lipschitzOn fun p hp => ?_).trans ?_
    · obtain ⟨hp₁, q₁, hq₁⟩ := hp
      have hat : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFun e) (γ a.1 p.1) := hq₁ ▸
        contMDiffAt_invFun he.contMDiff hemb
          ((he q₁).mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)).bijective
      have h₁ : ContDiffWithinAt ℝ 1 (fun r => invFun e (γ a.1 r)) (S a.1) p.1 :=
        contMDiffWithinAt_iff_contDiffWithinAt.1
          ((hat.comp_contMDiffWithinAt p.1 (hγ a.1 p.1 hp₁)).of_le (by simp))
      have hf : ContDiffWithinAt ℝ 1 (f a) (S a.1 ×ˢ univ) p :=
        contDiffWithinAt_const.add (contDiffWithinAt_snd.smul
          ((h₁.comp p contDiffWithinAt_fst fun r hr => hr.1).sub contDiffWithinAt_const))
      obtain ⟨C, t, ht, hlip⟩ := hf.exists_lipschitzOnWith ((hS a.1).prod convex_univ)
      exact ⟨C, t,
        nhdsWithin_mono p (show s a ⊆ S a.1 ×ˢ univ from fun r hr => ⟨hr.1, trivial⟩) ht, hlip⟩
    · refine (dimH_mono (subset_univ _)).trans ?_
      rw [Real.dimH_univ_eq_finrank]
      simp
  have hl : ∀ a, dimH (range (l a)) ≤ 2 := fun a => by
    refine (ContDiff.dimH_range_le (f := l a) (by fun_prop)).trans ?_
    simp
  have hdim : dimH ((⋃ a, f a '' s a) ∪ ⋃ a, range (l a)) ≤ 2 := by
    rw [dimH_union, dimH_iUnion, dimH_iUnion]
    exact max_le (iSup_le hf) (iSup_le hl)
  obtain ⟨c, hcU, hc⟩ := (dense_compl_of_dimH_lt_finrank (hdim.trans_lt (by
    rw [finrank_euclideanSpace_fin]; norm_num))).inter_open_nonempty U hU hne
  simp only [mem_compl_iff, mem_union, not_or] at hc
  refine ⟨c, hcU, fun q hq => ⟨fun x i hx t hct => ?_, fun q' hq' t hct => ?_⟩⟩
  · obtain ⟨u, hu, hux⟩ := hx
    refine hc.1 (mem_iUnion.2 ⟨(i, ⟨q, hq⟩), (u, t), ⟨hu, x, hux.symm⟩, ?_⟩)
    simp only [f, hux, leftInverse_invFun hemb.injective x]
    exact hct.symm
  · exact hc.2 (mem_iUnion.2 ⟨(⟨q, hq⟩, ⟨q', hq'⟩), t, hct.symm⟩)

variable [T2Space M]

/-- A coordinate ball is dilated about a centre along the rays: there is an isotopy, the identity
outside the image, whose inverse maps the points at distance at most two from the centre to
points closer than any given positive bound and scales every vector from the centre by a factor in
`(0, 1]`. -/
theorem exists_radial_dilation (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e) (hemb : IsOpenEmbedding e)
    (c : E3) {η : ℝ} (hη : 0 < η) :
    ∃ Φ : ℝ → (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∃ K, IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ t x = x) ∧
      (∀ t x, x ∉ range e → (Φ t).symm x = x) ∧
      (∀ t v, ∃ s ∈ Ioc (0 : ℝ) 1, (Φ t).symm (e v) = e (c + s • (v - c))) ∧
      ∀ v ∈ closedBall c 2, (Φ 1).symm (e v) ∈ e '' ball c η := by
  set δ := min (1 / 2) (η / 3)
  have hδ0 : 0 < δ := lt_min one_half_pos (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδη : δ * 2 < η := by linarith [min_le_right (1 / 2 : ℝ) (η / 3)]
  set f : ℝ → ℝ → ℝ := fun t u =>
    1 - Real.smoothTransition t * (1 - δ) * (1 - Real.smoothTransition ((u - 4) / 5))
  have hsm : ∀ x, 0 ≤ Real.smoothTransition x ∧ Real.smoothTransition x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hf0 : ∀ t u, 0 < f t u ∧ f t u ≤ 1 := fun t u => by
    obtain ⟨h1, h2⟩ := hsm t
    obtain ⟨h3, h4⟩ := hsm ((u - 4) / 5)
    have h5 : Real.smoothTransition t * (1 - δ) * (1 - Real.smoothTransition ((u - 4) / 5)) ≤
        1 * (1 - δ) * 1 := by
      gcongr <;> linarith
    have h6 : 0 ≤ Real.smoothTransition t * (1 - δ) *
        (1 - Real.smoothTransition ((u - 4) / 5)) :=
      mul_nonneg (mul_nonneg h1 (by linarith)) (by linarith)
    constructor <;> simp only [f] <;> linarith
  have hmono : ∀ t, Monotone (f t) := fun t u w huw => by
    have := Real.smoothTransition.monotone
      (show (u - 4) / 5 ≤ (w - 4) / 5 by linarith)
    have hk : 0 ≤ Real.smoothTransition t * (1 - δ) := mul_nonneg (hsm t).1 (by linarith)
    simp only [f]
    nlinarith
  have hfs : ∀ t, ContDiff ℝ ∞ (f t) := fun t => contDiff_const.sub (contDiff_const.mul
    (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))))
  set C : ℝ → E3 → E3 := fun t => radialScaleAbout c (f t)
  have hC : ContDiff ℝ ∞ fun p : ℝ × E3 => C p.1 p.2 :=
    contDiff_const.add (((contDiff_const.sub (((Real.smoothTransition.contDiff.comp
      contDiff_fst).mul contDiff_const).mul (contDiff_const.sub
        (Real.smoothTransition.contDiff.comp ((((contDiff_snd.sub contDiff_const).norm_sq ℝ).sub
          contDiff_const).div_const _)))))).smul (contDiff_snd.sub contDiff_const))
  obtain ⟨ψ, hψ, hψC, hCψ⟩ := exists_inverse_family hC
    (fun t => radialScaleAbout_bijective (hfs t).continuous (fun u => (hf0 t u).1) (hmono t))
    fun t q => LinearMap.ker_eq_bot.1 (by
      by_contra h
      exact (det_fderiv_radialScaleAbout_pos (c := c) (hfs t) (fun u => (hf0 t u).1)
        (hmono t) q).ne'
        (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h))
  have hout : ∀ t, ∀ v ∉ closedBall c 3, C t v = v := fun t v hv => by
    rw [mem_closedBall, dist_eq_norm, not_le] at hv
    have : f t (‖v - c‖ ^ 2) = 1 := by
      simp only [f, Real.smoothTransition.one_of_one_le
        (show (1 : ℝ) ≤ (‖v - c‖ ^ 2 - 4) / 5 by nlinarith)]
      ring
    simp [C, radialScaleAbout, this]
  have hout' : ∀ t, ∀ v ∉ closedBall c 3, ψ t v = v := fun t v hv => by
    conv_lhs => rw [← hout t v hv]
    exact hψC t v
  have hK : IsCompact (e '' closedBall c 3) := (isCompact_closedBall _ _).image hemb.continuous
  have hcomp : ∀ (φ : ℝ → E3 → E3) t a b, e a = e b → e (φ t a) = e (φ t b) :=
    fun φ t a b h => by rw [hemb.injective h]
  have happ : ∀ (φ : ℝ → E3 → E3) t v, extendById e (φ t) (e v) = e (φ t v) :=
    fun φ t v => extendById_apply_of_compatible (hcomp φ) t v
  have hinv : ∀ {α β : ℝ → E3 → E3}, (∀ t q, α t (β t q) = q) →
      ∀ t x, extendById e (α t) (extendById e (β t) x) = x := fun {α β} h t x => by
    by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      rw [happ, happ, h]
    · rw [extendById_of_notMem_range hx, extendById_of_notMem_range hx]
  have hs := contMDiff_extendById_of_compatible he hK hC (hcomp C) hout
  have hs' := contMDiff_extendById_of_compatible he hK hψ (hcomp ψ) hout'
  let Φ : ℝ → (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) := fun t =>
    { toFun := extendById e (ψ t)
      invFun := extendById e (C t)
      left_inv := hinv hCψ t
      right_inv := hinv hψC t
      contMDiff_toFun := hs'.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hs.comp (contMDiff_const.prodMk contMDiff_id) }
  have hψ0 : ∀ v, ψ 0 v = v := fun v => by
    conv_lhs => rw [show v = C 0 v by simp [C, radialScaleAbout, f, Real.smoothTransition.zero]]
    exact hψC 0 v
  refine ⟨Φ, hs', hs, fun x => ?_, ⟨_, hK, fun t x hx =>
    extendById_of_notMem_image (hcomp ψ) hout' hx t⟩, fun t x hx =>
    extendById_of_notMem_range hx t, fun t v => ⟨f t (‖v - c‖ ^ 2), hf0 _ _, happ C t v⟩,
    fun v hv => ⟨C 1 v, ?_, (happ C 1 v).symm⟩⟩
  · change extendById e (ψ 0) x = x
    by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      rw [happ, hψ0]
    · exact extendById_of_notMem_range hx 0
  · rw [mem_closedBall, dist_eq_norm] at hv
    have h4 : f 1 (‖v - c‖ ^ 2) = δ := by
      simp only [f, Real.smoothTransition.one, Real.smoothTransition.zero_of_nonpos
        (show (‖v - c‖ ^ 2 - 4) / 5 ≤ 0 by nlinarith [norm_nonneg (v - c)])]
      ring
    rw [mem_ball, dist_eq_norm]
    simp only [C, radialScaleAbout, h4, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
    exact (mul_le_mul_of_nonneg_left hv hδ0.le).trans_lt hδη

/-- A compact set covered by countably many curves is carried off a closed coordinate ball,
finitely many continuously differentiable segments and finitely many points off it by an isotopy
whose inverse moves those points in the ball along segments to a centre. -/
theorem exists_radial_isotopy_disjoint [IsManifold (𝓡 3) ∞ M]
    (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e) (hemb : IsOpenEmbedding e)
    {ι κ : Type*} [Finite ι] [Countable κ] {γ : κ → ℝ → M} {S : κ → Set ℝ}
    (hS : ∀ i, Convex ℝ (S i)) (hγ : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (γ i) (S i)) {A : Set M}
    (hA : IsCompact A) (hAγ : A ⊆ ⋃ i, γ i '' S i) {P : Set M} (hP : P.Finite)
    (hPA : Disjoint P A) {σ : ι → ℝ → M}
    (hσ : ∀ j, ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 (σ j) (Icc 0 1)) :
    ∃ c ∈ ball (0 : E3) 1, ∃ Φ : ℝ → (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∃ K, IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ t x = x) ∧
      Disjoint (Φ 1 '' A) ((e '' closedBall 0 1 ∪ ⋃ j, σ j '' Icc 0 1) ∪ P) ∧
      (∀ q, e q ∈ P → q ≠ c ∧ Disjoint A (e '' segment ℝ c q) ∧
        Disjoint (Φ 1 '' A) (e '' segment ℝ c q) ∧
        (∀ q', e q' ∈ P → q' ≠ q → ∀ s : ℝ, q' - c ≠ s • (q - c)) ∧
        ∀ t, ∃ s ∈ Ioc (0 : ℝ) 1, (Φ t).symm (e q) = e (c + s • (q - c))) ∧
      ∀ p ∈ P, p ∉ range e → ∀ t, Φ t p = p := by
  -- the centre
  have hQ : (e ⁻¹' P).Finite := hP.preimage hemb.injective.injOn
  obtain ⟨c, hc, hcA⟩ := exists_radial_centre he hemb hS hγ
    (hQ.countable.insert (0 : E3)) isOpen_ball (nonempty_ball.2 (zero_lt_one (α := ℝ)))
  have hcmem : ∀ {x}, e x ∈ A → x ≠ c := fun {x} hx hxc => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hAγ hx)
    exact (hcA 0 (mem_insert _ _)).1 x i hi 1 (by simp [hxc])
  have hseg : ∀ q, e q ∈ P → ∀ θ ∈ Icc (0 : ℝ) 1, e (c + θ • (q - c)) ∉ A := fun q hq θ hθ hA' => by
    rcases eq_or_ne θ 1 with rfl | hne
    · exact disjoint_left.1 hPA hq (by simpa using hA')
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hAγ hA')
      refine (hcA q (mem_insert_of_mem _ hq)).1 _ i hi (1 - θ)⁻¹ ?_
      rw [show c + θ • (q - c) - q = (1 - θ) • (c - q) by
        simp only [smul_sub, sub_smul, one_smul]; abel, inv_smul_smul₀ (sub_ne_zero.2 hne.symm),
        add_sub_cancel]
  -- the dilation
  obtain ⟨η, hη, hηA⟩ := Metric.isOpen_iff.1 (hA.isClosed.isOpen_compl.preimage hemb.continuous)
    c fun h => hcmem h rfl
  obtain ⟨Ξ, hΞ, hΞ', hΞ0, ⟨K, hK, hΞK⟩, hΞe, hΞseg, hΞball⟩ :=
    exists_radial_dilation he hemb c hη
  set A₁ := Ξ 1 '' A
  set O := (e '' closedBall 0 1 ∪ e '' ⋃ q ∈ e ⁻¹' P, segment ℝ c q) ∪ P
  have hOA : Disjoint A₁ O := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ((⟨v, hv, hvx⟩ | ⟨v, hv, hvx⟩) | hmem)
    · have hv' : v ∈ closedBall c 2 := by
        rw [mem_closedBall, mem_ball, dist_zero_right] at *
        linarith [dist_le_norm_add_norm v c]
      obtain ⟨w, hw, hwx⟩ := hΞball v hv'
      rw [hvx, Diffeomorph.symm_apply_apply] at hwx
      exact hηA hw (show e w ∈ A from hwx.symm ▸ hx)
    · obtain ⟨q, hq, hv⟩ := mem_iUnion₂.1 hv
      rw [segment_eq_image'] at hv
      obtain ⟨θ, hθ, rfl⟩ := hv
      obtain ⟨s, hs, hsx⟩ := hΞseg 1 (c + θ • (q - c))
      rw [hvx, Diffeomorph.symm_apply_apply, add_sub_cancel_left, smul_smul] at hsx
      exact hseg q hq (s * θ)
        ⟨mul_nonneg hs.1.le hθ.1, mul_le_one₀ hs.2 hθ.1 hθ.2⟩ (hsx ▸ hx)
    · by_cases hr : Ξ 1 x ∈ range e
      · obtain ⟨q, hqx⟩ := hr
        obtain ⟨s, hs, hsx⟩ := hΞseg 1 q
        rw [hqx, Diffeomorph.symm_apply_apply] at hsx
        exact hseg q (show e q ∈ P from hqx ▸ hmem) s ⟨hs.1.le, hs.2⟩ (hsx ▸ hx)
      · have := hΞe 1 _ hr
        rw [Diffeomorph.symm_apply_apply] at this
        exact disjoint_left.1 hPA (this ▸ hmem) hx
  have hO : IsCompact O := (((isCompact_closedBall _ _).image hemb.continuous).union
    ((hQ.isCompact_biUnion fun q _ => (segment_eq_image' ℝ c q) ▸
      isCompact_Icc.image (by fun_prop)).image hemb.continuous)).union hP.isCompact
  -- off the segments
  have hm : MapsTo (fun t : ℝ => (1 - Real.cos t) / 2) univ (Icc 0 1) := fun t _ =>
    ⟨by linarith [Real.cos_le_one t], by linarith [Real.neg_one_le_cos t]⟩
  have hp : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) 1 (σ j ∘ fun t : ℝ => (1 - Real.cos t) / 2) := fun j =>
    contMDiffOn_univ.1 ((hσ j).comp
      ((contDiff_const.sub Real.contDiff_cos).div_const 2).contMDiff.contMDiffOn hm)
  have hclosed : IsClosed (⋃ j, σ j '' Icc 0 1) :=
    isClosed_iUnion_of_finite fun j =>
      (isCompact_Icc.image_of_continuousOn (hσ j).continuousOn).isClosed
  have hcover : (⋃ j, σ j '' Icc 0 1) ⊆
      ⋃ j, range (σ j ∘ fun t : ℝ => (1 - Real.cos t) / 2) := iUnion_mono fun j => by
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨Real.arccos (1 - 2 * s), ?_⟩
    rw [comp_apply, Real.cos_arccos (by linarith) (by linarith)]
    ring_nf
  obtain ⟨_, ⟨Ψ, hΨ, hΨ', hΨ0, rfl, L, hL, hLO, hΨL⟩, hd⟩ :=
    exists_isIsotopicToIdIn_disjoint_of_subset_curves hp hclosed hcover hS
      (fun i => (Ξ 1).contMDiff.comp_contMDiffOn (hγ i)) (hA.image (Ξ 1).contMDiff.continuous)
      ((image_mono hAγ).trans_eq (by simp only [image_iUnion, ← image_comp]))
      isCompact_empty (empty_disjoint _) hO.isClosed.isOpen_compl
      (subset_compl_iff_disjoint_right.2 hOA)
  rw [empty_union] at hd
  have hfix : ∀ t, ∀ y ∈ O, Ψ t y = y ∧ (Ψ t).symm y = y := fun t y hy => by
    have h1 : Ψ t y = y := hΨL t y fun h => hLO h hy
    exact ⟨h1, by conv_lhs => rw [← h1, Diffeomorph.symm_apply_apply]⟩
  have hd' : Disjoint (Ψ 1 '' A₁) O := disjoint_left.2 fun y ⟨x, hx, hxy⟩ hy =>
    disjoint_left.1 hOA hx ((Ψ 1).injective (hxy.trans (hfix 1 y hy).1.symm) ▸ hy)
  have hqO : ∀ q, e q ∈ P → e '' segment ℝ c q ⊆ O := fun q hq =>
    (image_mono (subset_biUnion_of_mem (u := fun q => segment ℝ c q) hq)).trans
      (subset_union_right.trans subset_union_left)
  refine ⟨c, hc, fun t => (Ξ t).trans (Ψ t), hΨ.comp (contMDiff_fst.prodMk hΞ),
    hΞ'.comp (contMDiff_fst.prodMk hΨ'), fun x => ?_, ⟨K ∪ L, hK.union hL, fun t x hx => ?_⟩,
    ?_, fun q hq => ⟨fun h => ?_, ?_, ?_, fun q' hq' hne s hs => ?_, fun t => ?_⟩,
    fun p hp hr t => ?_⟩
  · change Ψ 0 (Ξ 0 x) = x
    rw [hΞ0, hΨ0]
  · rw [mem_union, not_or] at hx
    change Ψ t (Ξ t x) = x
    rw [hΞK t x hx.1, hΨL t x hx.2]
  · rw [show ⇑((Ξ 1).trans (Ψ 1)) = Ψ 1 ∘ Ξ 1 from rfl, image_comp]
    exact (((hd'.mono_right (subset_union_left.trans subset_union_left)).union_right
      hd).union_right (hd'.mono_right subset_union_right))
  · exact (hcA q (mem_insert_of_mem _ hq)).2 q (mem_insert_of_mem _ hq) 0 (by simp [h])
  · rw [disjoint_left]
    rintro _ hx ⟨v, hv, rfl⟩
    rw [segment_eq_image'] at hv
    obtain ⟨θ, hθ, rfl⟩ := hv
    exact hseg q hq θ hθ hx
  · rw [show ⇑((Ξ 1).trans (Ψ 1)) = Ψ 1 ∘ Ξ 1 from rfl, image_comp]
    exact hd'.mono_right (hqO q hq)
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact hne (by simpa using hs)
    · refine (hcA q (mem_insert_of_mem _ hq)).2 q' (mem_insert_of_mem _ hq') (1 - s)⁻¹ ?_
      rw [show q' - q = (1 - s) • (c - q) by
        rw [← sub_sub_sub_cancel_right q' q c, hs]
        simp only [smul_sub, sub_smul, one_smul]; abel, inv_smul_smul₀ (sub_ne_zero.2 hs1.symm),
        add_sub_cancel]
  · obtain ⟨s, hs, hst⟩ := hΞseg t q
    refine ⟨s, hs, ?_⟩
    change (Ξ t).symm ((Ψ t).symm (e q)) = _
    rw [(hfix t _ (.inr hq)).2, hst]
  · change Ψ t (Ξ t p) = p
    have hfixp : Ξ t p = p := by
      conv_lhs => rw [← hΞe t p hr, Diffeomorph.apply_symm_apply]
    rw [hfixp, (hfix t p (.inr hp)).1]

end Canon

end
