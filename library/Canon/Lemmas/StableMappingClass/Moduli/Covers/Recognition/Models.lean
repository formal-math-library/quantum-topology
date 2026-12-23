/-
The local models on a curve that follows a branched cover.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Count
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Points

/-!
# The local models of a following curve

On a curve following a cover the part over the disc of values of a critical point, node or mark is
parametrised by the model of the branch values there: `u ^ 2 + δ` at a critical point, `u + δ` on
two discs at a node that is kept and `u + t / u + δ` at one that is smoothed, glued to the lift
along the collars.  At a mark it is a disc parametrised by the values.

## Main definitions

* `StableMappingClass.Moduli.CoverDiscs.cutSite`: the critical point or node of a cut disc.
* `StableMappingClass.Moduli.CoverDiscs.IsSiteModel`: maps of the models of a site as above.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.Follows.exists_crit_model`,
  `StableMappingClass.Moduli.CoverDiscs.Follows.exists_node_model`,
  `StableMappingClass.Moduli.CoverDiscs.Follows.exists_mark_chart`.
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- The critical point or node of a cut disc. -/
def cutSite : Cut F.crit C.nodes → Fin F.crit ⊕ Fin C.nodes ⊕ Fin n
  | .inl j => .inl j
  | .inr p => .inr (.inl p.1)

/-- The maps `ψ` of the models of the parameter `w` at the site `i` into a following curve: they
are injective holomorphic parametrisations of the part over the disc of values, carry the model
function to `G` and are glued to the lift along the collars. -/
structure IsSiteModel (f : C.carrier → ℂ) (r : ℂ) (R η : ℝ) {D : StableNodalCurve g n}
    (h : C.carrier → D.carrier) (G : D.carrier → ℂ) (neck : Fin C.nodes → Set D.carrier)
    (cap : Fin n → Set D.carrier) (Φ : C.carrier → D.carrier)
    (i : Fin F.crit ⊕ Fin C.nodes ⊕ Fin n) (w : Param F.crit C.nodes n)
    (ψ : Cut F.crit C.nodes → ℂ → D.carrier) : Prop where
  mdifferentiableOn : ∀ p, F.cutSite p = i → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ψ p) (pieceDom w p)
  injOn : ∀ p, F.cutSite p = i → InjOn (ψ p) (pieceDom w p)
  mapsTo : ∀ p, F.cutSite p = i →
    MapsTo (ψ p) (pieceDom w p) (F.sitePart f r R η h G neck cap i)
  disjoint : ∀ p p', F.cutSite p = i → F.cutSite p' = i → p ≠ p' →
    Disjoint (ψ p '' pieceDom w p) (ψ p' '' pieceDom w p')
  cover : ∀ y ∈ F.sitePart f r R η h G neck cap i,
    ∃ p, F.cutSite p = i ∧ y ∈ ψ p '' pieceDom w p
  apply_eq : ∀ p, F.cutSite p = i → ∀ u ∈ pieceDom w p, G (ψ p u) = F.pieceFun f r w p u
  glue : ∀ s, F.cutSite s = i → ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < 2 →
    ψ (pieceSource w s) (toPiece w s z) = Φ ((F.coord (.inl s)).symm z)

variable {F}

/-- A continuous choice between two different continuous functions on a preconnected set is
constant. -/
theorem eqOn_or_eqOn_of_isPreconnected {S : Set ℂ} (hS : IsPreconnected S) {u A B : ℂ → ℂ}
    (hu : ContinuousOn u S) (hA : ContinuousOn A S) (hB : ContinuousOn B S)
    (hne : ∀ z ∈ S, A z ≠ B z) (hcases : ∀ z ∈ S, u z = A z ∨ u z = B z) :
    EqOn u A S ∨ EqOn u B S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact Or.inl (eqOn_empty _ _)
  set q : ℂ → ℂ := fun z => (u z - A z) / (B z - A z)
  have hmaps : MapsTo q S ({0, 1} : Set ℂ) := fun z hz => by
    rcases hcases z hz with e | e
    · exact Or.inl (by simp [q, e])
    · exact Or.inr (by simp [q, e, div_self (sub_ne_zero.2 (hne z hz).symm)])
  have hconst : ∀ z ∈ S, q z = q z₀ := fun z hz => hS.constant_of_mapsTo (Set.toFinite _).isDiscrete
    ((hu.sub hA).div (hB.sub hA) fun v hv => sub_ne_zero.2 (hne v hv).symm) hmaps hz hz₀
  rcases hcases z₀ hz₀ with e | e
  · refine Or.inl fun z hz => (hcases z hz).resolve_right fun e' => ?_
    have h0 : q z = q z₀ := hconst z hz
    simp [q, e, e', div_self (sub_ne_zero.2 (hne z hz).symm)] at h0
  · refine Or.inr fun z hz => (hcases z hz).resolve_left fun e' => ?_
    have h0 : q z = q z₀ := hconst z hz
    simp [q, e, e', div_self (sub_ne_zero.2 (hne z₀ hz₀).symm)] at h0

variable {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ} {R η : ℝ}
  {D : StableNodalCurve g n} {h : C.carrier → D.carrier} {G : D.carrier → ℂ} {q : P → D.carrier}
  {neck : Fin C.nodes → Set D.carrier} {cap : Fin n → Set D.carrier} {U : Set C.carrier}
  {Φ : C.carrier → D.carrier}

namespace Follows

variable (hF : F.Follows f P r R η D h G q neck cap U Φ)
include hF

/-- The lift of a collar point is over the disc of values of its site. -/
theorem lift_mem_sitePart {i : Fin F.crit ⊕ Fin C.nodes ⊕ Fin n}
    {s : Cut F.crit C.nodes ⊕ Fin n} (hs : s ∈ F.siteDiscs i) {z : ℂ} (hz : 2 * η < ‖z‖)
    (hz' : ‖z‖ < 2) : Φ ((F.coord s).symm z) ∈ F.sitePart f r R η h G neck cap i := by
  have hr := norm_pos_iff.2 hF.scale_ne_zero
  have hzU := hF.ring_subset s (mem_image_of_mem _ (show z ∈ ball (0 : ℂ) 2 \ closedBall 0 (2 * η)
    from ⟨mem_ball_zero_iff.2 hz', fun hle => hz.not_ge (mem_closedBall_zero_iff.1 hle)⟩))
  have hG := hF.apply_symm (hz'.le.trans hF.forms.two_lt.le) hzU
  have hmem : z ∈ ball (0 : ℂ) 2 \ closedBall 0 (2 * η) :=
    ⟨mem_ball_zero_iff.2 hz', fun hle => hz.not_ge (mem_closedBall_zero_iff.1 hle)⟩
  rcases i with j | k | m
  · obtain rfl := hs
    obtain ⟨v, -, hv, -, hΦ⟩ := hF.exists_apply_eq (s := .inl (.inl j)) hz'.le hz.le
    refine ⟨hΦ ▸ mem_image_of_mem h ⟨v, mem_closedBall_zero_iff.2 hv.le, rfl⟩, ?_⟩
    rw [mem_preimage, hG, mem_ball_iff_norm]
    change ‖f (F.center (.inl (.inl j))) + r ^ 2 * z ^ 2 - f (F.center (.inl (.inl j)))‖ < _
    rw [add_sub_cancel_left, norm_mul, norm_pow, norm_pow]
    have h4 : ‖z‖ ^ 2 < 4 := by nlinarith [norm_nonneg z]
    change _ < 4 * ‖r‖ ^ 2
    nlinarith [mul_lt_mul_of_pos_left h4 (pow_pos hr 2)]
  · obtain ⟨t, ⟨b, rfl⟩, rfl⟩ := hs
    refine ⟨IsPiece.liftRing_subset hF (σ := nodeSites k) ⟨b, rfl⟩
      (mem_image_of_mem Φ (mem_image_of_mem _ hmem)), ?_⟩
    rw [mem_preimage, hG, mem_ball_iff_norm, normalForm_site]
    change ‖f (F.siteCentre (.inl (k, b))) + r * z - _‖ < 2 * ‖r‖
    rw [hF.node_centre_eq, add_sub_cancel_left, norm_mul]
    nlinarith
  · obtain rfl := hs
    have hsub := IsPiece.liftRing_subset (M := cap m) hF
      (Set.mem_singleton (Sum.inr m : (Fin C.nodes × Bool) ⊕ Fin n))
    refine ⟨hsub (mem_image_of_mem Φ (mem_image_of_mem _ hmem)), ?_⟩
    rw [mem_preimage, hG, mem_ball_iff_norm]
    change ‖f (F.center (.inr m)) + r * z - f (F.center (.inr m))‖ < 2 * ‖r‖
    rw [add_sub_cancel_left, norm_mul]
    nlinarith

/-- The lift is continuous in the coordinate on a collar. -/
theorem continuousOn_lift (s : Cut F.crit C.nodes ⊕ Fin n) :
    ContinuousOn (fun z => Φ ((F.coord s).symm z)) (ball (0 : ℂ) 2 \ closedBall 0 1) := by
  have hsub : ball (0 : ℂ) 2 \ closedBall 0 1 ⊆ ball 0 2 \ closedBall 0 (2 * η) :=
    sdiff_subset_sdiff_right (closedBall_subset_closedBall (by linarith [hF.small]))
  refine (hF.mdifferentiableOn.continuousOn.mono (hF.ring_subset s)).comp
    ((F.coord s).continuousOn_symm.mono (sdiff_subset.trans
      (ball_subset_closedBall.trans (F.closedBall_subset s)))) fun z hz =>
        mem_image_of_mem _ (hsub hz)

/-- **The model at a critical point.** -/
theorem exists_crit_model (j : Fin F.crit) {p : D.carrier}
    (hQ : Necks.IsFiniteCover G (F.sitePart f r R η h G neck cap (.inl j))
      (ball (F.siteValue f (.inl j)) (F.siteScale r (.inl j))) {p} 2)
    (hp : ‖G p - F.siteValue f (.inl j)‖ < 2 * ‖r‖ ^ 2 * η ^ 2) :
    ∃ δ : ℂ, ‖δ‖ ≤ 3 * η ∧ ∀ w : Param F.crit C.nodes n, ‖w‖ < 1 / 8 → w.1 j = δ →
      ∃ ψ, F.IsSiteModel f r R η h G neck cap Φ (.inl j) w ψ := by
  have hr := norm_pos_iff.2 hF.scale_ne_zero
  have hr2 : (r ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 hF.scale_ne_zero
  set a := F.siteValue f (.inl j) with ha
  obtain ⟨e, he, hsrc, htgt, heq⟩ := hQ.exists_square_chart (show 0 < F.siteScale r (.inl j) by
    change 0 < 4 * ‖r‖ ^ 2
    positivity)
  refine ⟨(G p - a) / r ^ 2, ?_, fun w hw hwj => ?_⟩
  · rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
    have h1 : 2 * η ^ 2 ≤ 3 * η := by nlinarith [hF.small, hF.pos]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖r‖)]
  set δ := (G p - a) / r ^ 2
  have hGp : G p = a + r ^ 2 * δ := by rw [mul_div_cancel₀ _ hr2, add_sub_cancel]
  -- on the collar the chart is a root
  have hring : ∀ z ∈ ball (0 : ℂ) 2 \ closedBall 0 1,
      Φ ((F.coord (.inl (.inl j))).symm z) ∈ e.source ∧ ‖-δ‖ < ‖z‖ ^ 2 ∧
      e (Φ ((F.coord (.inl (.inl j))).symm z)) ^ 2 = (r * critRoot (-δ) z) ^ 2 := by
    rintro z ⟨hz, hz'⟩
    rw [mem_ball_zero_iff] at hz
    rw [mem_closedBall_zero_iff, not_le] at hz'
    have hmem := hF.lift_mem_sitePart (i := .inl j) (s := .inl (.inl j)) rfl
      (by linarith [hF.small]) hz
    have hsmall : ‖-δ‖ < ‖z‖ ^ 2 := by
      rw [← hwj]
      exact norm_crit_lt_sq hw j hz'
    refine ⟨hsrc.symm ▸ hmem, hsmall, ?_⟩
    have hzU : (F.coord (.inl (.inl j))).symm z ∈ U := hF.subset
      (hF.symm_mem_outside (hz.le.trans hF.forms.two_lt.le) (by linarith [hF.small]))
    have h1 := heq _ hmem
    rw [hF.apply_symm (hz.le.trans hF.forms.two_lt.le) hzU] at h1
    change a + r ^ 2 * z ^ 2 = _ at h1
    rw [mul_pow, critRoot_sq hsmall]
    rw [hGp] at h1
    linear_combination -h1
  have hconn := Necks.isPreconnected_ring (0 : ℂ) zero_le_one 2
  have hcont : ContinuousOn (fun z => e (Φ ((F.coord (.inl (.inl j))).symm z)))
      (ball (0 : ℂ) 2 \ closedBall 0 1) :=
    e.continuousOn.comp (hF.continuousOn_lift _) fun z hz => (hring z hz).1
  have hroot : ContinuousOn (fun z => r * critRoot (-δ) z) (ball (0 : ℂ) 2 \ closedBall 0 1) :=
    continuousOn_const.mul fun z hz => ((analyticAt_critRoot (hring z hz).2.1).continuousAt.comp
      (f := fun z => ((-δ), z)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hne : ∀ z ∈ ball (0 : ℂ) 2 \ closedBall 0 1,
      r * critRoot (-δ) z ≠ -(r * critRoot (-δ) z) := fun z hz h0 => by
    rw [self_eq_neg, mul_eq_zero, or_iff_right hF.scale_ne_zero] at h0
    have h1 := critRoot_sq (hring z hz).2.1
    rw [h0] at h1
    have h2 : ‖z‖ ^ 2 = ‖-δ‖ := by
      rw [← norm_pow, show z ^ 2 = -(-δ) by linear_combination -h1, norm_neg]
    linarith [(hring z hz).2.1]
  obtain ⟨σ, hσ, hσe⟩ : ∃ σ : ℂ, σ ^ 2 = 1 ∧ ∀ z ∈ ball (0 : ℂ) 2 \ closedBall 0 1,
      e (Φ ((F.coord (.inl (.inl j))).symm z)) = σ * (r * critRoot (-δ) z) := by
    rcases eqOn_or_eqOn_of_isPreconnected hconn hcont hroot hroot.neg hne
      (fun z hz => sq_eq_sq_iff_eq_or_eq_neg.1 (hring z hz).2.2) with h' | h'
    · exact ⟨1, one_pow 2, fun z hz => by rw [one_mul]; exact h' hz⟩
    · exact ⟨-1, by norm_num, fun z hz => by rw [neg_one_mul]; exact h' hz⟩
  have hσ0 : σ ≠ 0 := fun h0 => by rw [h0] at hσ; norm_num at hσ
  have hdom : ∀ u : ℂ, u ∈ pieceDom w (.inl j) ↔ σ * (r * u) ∈ e.target := fun u => by
    rw [htgt, mem_pieceDom]
    simp only [pieceRoom, mem_univ, true_and, pieceRadius, hwj, mem_ofPred_eq, mem_ball_iff_norm]
    rw [mul_pow, hσ, one_mul, hGp, Real.sqrt_lt' two_pos,
      show a + r ^ 2 * δ + (r * u) ^ 2 - a = r ^ 2 * (u ^ 2 + δ) by ring, norm_mul, norm_pow]
    change _ ↔ ‖r‖ ^ 2 * _ < 4 * ‖r‖ ^ 2
    rw [mul_comm 4, mul_lt_mul_iff_of_pos_left (pow_pos hr 2)]
    norm_num
  have hcut : ∀ p', F.cutSite p' = .inl j → p' = .inl j := by
    rintro (j' | ⟨k, b⟩) h' <;> simp_all [cutSite]
  have heσ : ∀ u : ℂ, u ∈ pieceDom w (.inl j) → e.symm (σ * (r * u)) ∈ e.source := fun u hu =>
    e.map_target ((hdom u).1 hu)
  refine ⟨fun _ u => e.symm (σ * (r * u)), ⟨fun p' h' => ?_, fun p' h' => ?_, fun p' h' u hu => ?_,
    fun p' p'' h' h'' hne' => absurd ((hcut p' h').trans (hcut p'' h'').symm) hne', fun y hy => ?_,
    fun p' h' u hu => ?_, fun s h' z hz hz' => ?_⟩⟩
  · obtain rfl := hcut p' h'
    exact ((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (n := ω) (by simp)).comp
      (((differentiable_id.const_mul r).const_mul σ).mdifferentiable.mdifferentiableOn)
      fun u hu => (hdom u).1 hu
  · obtain rfl := hcut p' h'
    exact fun u hu u' hu' he' => mul_left_cancel₀ hF.scale_ne_zero (mul_left_cancel₀ hσ0
      (e.symm.injOn ((hdom u).1 hu) ((hdom u').1 hu') he'))
  · obtain rfl := hcut p' h'
    exact hsrc ▸ heσ u hu
  · have hys : y ∈ e.source := hsrc.symm ▸ hy
    refine ⟨.inl j, rfl, e y / (σ * r), ?_, ?_⟩
    · rw [hdom, ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hσ0 hF.scale_ne_zero)]
      exact e.map_source hys
    · change e.symm (σ * (r * (e y / (σ * r)))) = y
      rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hσ0 hF.scale_ne_zero), e.left_inv hys]
  · obtain rfl := hcut p' h'
    rw [heq _ (hsrc ▸ heσ u hu), e.right_inv ((hdom u).1 hu)]
    simp only [pieceFun, hwj]
    rw [mul_pow, hσ, hGp, show f (F.center (.inl (.inl j))) = a from rfl]
    ring
  · obtain rfl := hcut s h'
    have hzS : z ∈ ball (0 : ℂ) 2 \ closedBall 0 1 :=
      ⟨mem_ball_zero_iff.2 hz', fun hle => hz.not_ge (mem_closedBall_zero_iff.1 hle)⟩
    change e.symm (σ * (r * toPiece w (.inl j) z)) = _
    simp only [toPiece, hwj]
    rw [← hσe z hzS, e.left_inv (hring z hzS).1]

/-- **The model at a node.** -/
theorem exists_node_model (k : Fin C.nodes)
    (hpair : Disjoint (neck k) (D.branchSet ∪ range D.mark) → ∃ p₁ p₂, p₁ ≠ p₂ ∧
      (open scoped Classical in
        Necks.IsFiniteCover G (F.sitePart f r R η h G neck cap (.inr (.inl k)))
          (ball (F.siteValue f (.inr (.inl k))) (F.siteScale r (.inr (.inl k)))) {p₁, p₂} 2) ∧
      ‖G p₁ - F.siteValue f (.inr (.inl k))‖ < 3 * η * ‖r‖ ∧
      ‖G p₂ - F.siteValue f (.inr (.inl k))‖ < 3 * η * ‖r‖) :
    ∃ δ t : ℂ, ‖δ‖ ≤ 3 * η ∧ ‖t‖ ≤ 3 * η ∧
      (t = 0 ↔ ¬Disjoint (neck k) (D.branchSet ∪ range D.mark)) ∧
      ∀ w : Param F.crit C.nodes n, ‖w‖ < 1 / 8 → w.2.1 k = (δ, t) →
        ∃ ψ, F.IsSiteModel f r R η h G neck cap Φ (.inr (.inl k)) w ψ ∧
          (t = 0 → s(ψ (.inr (k, false)) 0, ψ (.inr (k, true)) 0) ∈ D.nodePairs ∧
            ψ (.inr (k, false)) 0 ∈ neck k) := by
  classical
  have hr := norm_pos_iff.2 hF.scale_ne_zero
  have hsmall := hF.small
  have hη := hF.pos
  set a := F.siteValue f (.inr (.inl k)) with ha
  have hcut : ∀ p' : Cut F.crit C.nodes, F.cutSite p' = .inr (.inl k) →
      ∃ b, p' = .inr (k, b) := by
    rintro (j' | ⟨k', b⟩) h'
    · simp [cutSite] at h'
    · exact ⟨b, by simp_all [cutSite]⟩
  have hring : ∀ b, ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < 2 →
      Φ ((F.coord (.inl (.inr (k, b)))).symm z) ∈ F.sitePart f r R η h G neck cap (.inr (.inl k)) ∧
      G (Φ ((F.coord (.inl (.inr (k, b)))).symm z)) = a + r * z := fun b z hz hz' => by
    refine ⟨hF.lift_mem_sitePart (i := .inr (.inl k)) ⟨.inl (k, b), ⟨b, rfl⟩, rfl⟩
      (by linarith) hz', ?_⟩
    rw [hF.apply_symm (hz'.le.trans hF.forms.two_lt.le) (hF.subset
      (hF.symm_mem_outside (hz'.le.trans hF.forms.two_lt.le) (by linarith)))]
    change f (F.siteCentre (.inl (k, b))) + r * z = _
    rw [hF.node_centre_eq]
  rcases hF.neck_cases k with ⟨hd, -⟩ | ⟨pt, M, hp, hdM, he, hM⟩
  · -- a smoothed node
    obtain ⟨p₁, p₂, hne, hQ, h1, h2⟩ := hpair hd
    obtain ⟨hGne, e, heat, hsrc, htgt, heq⟩ := hQ.exists_plumbing hne
      (show 0 < 2 * ‖r‖ by positivity)
    set δ := ((G p₁ + G p₂) / 2 - a) / r
    set t := ((G p₁ - G p₂) / 4) ^ 2 / r ^ 2
    have hmid : (G p₁ + G p₂) / 2 = a + r * δ := by
      rw [mul_div_cancel₀ _ hF.scale_ne_zero, add_sub_cancel]
    have hsq : ((G p₁ - G p₂) / 4) ^ 2 = r ^ 2 * t :=
      (mul_div_cancel₀ _ (pow_ne_zero 2 hF.scale_ne_zero)).symm
    have ht0 : t ≠ 0 := div_ne_zero (pow_ne_zero 2 (div_ne_zero (sub_ne_zero.2 hGne)
      (by norm_num))) (pow_ne_zero 2 hF.scale_ne_zero)
    refine ⟨δ, t, ?_, ?_, iff_of_false ht0 (not_not.2 hd), fun w hw hwk => ?_⟩
    · rw [norm_div, div_le_iff₀ hr, show (G p₁ + G p₂) / 2 - a = ((G p₁ - a) + (G p₂ - a)) / 2 by
        ring, norm_div, Complex.norm_ofNat]
      linarith [norm_add_le (G p₁ - a) (G p₂ - a)]
    · rw [norm_div, norm_pow, norm_pow, div_le_iff₀ (by positivity)]
      have h3 : ‖(G p₁ - G p₂) / 4‖ ≤ 2 * η * ‖r‖ := by
        rw [norm_div, Complex.norm_ofNat]
        have := norm_sub_le_norm_sub_add_norm_sub (G p₁) a (G p₂)
        rw [norm_sub_rev a] at this
        nlinarith
      have h4 : (2 * η) ^ 2 ≤ 3 * η := by nlinarith
      calc ‖(G p₁ - G p₂) / 4‖ ^ 2 ≤ (2 * η * ‖r‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ = (2 * η) ^ 2 * ‖r‖ ^ 2 := by ring
        _ ≤ 3 * η * ‖r‖ ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    have hw1 : (w.2.1 k).1 = δ := by rw [hwk]
    have hw2 : (w.2.1 k).2 = t := by rw [hwk]
    -- the chart, scaled, is one of the two roots
    set ring : Set ℂ := ball (0 : ℂ) 2 \ closedBall 0 1
    have hzn : ∀ z ∈ ring, 1 < ‖z‖ ∧ ‖z‖ < 2 := fun z hz =>
      ⟨not_le.1 fun hle => hz.2 (mem_closedBall_zero_iff.2 hle), mem_ball_zero_iff.1 hz.1⟩
    set u : Bool → ℂ → ℂ := fun b z => e (Φ ((F.coord (.inl (.inr (k, b)))).symm z)) / r
    have hmemS : ∀ b, ∀ z ∈ ring, Φ ((F.coord (.inl (.inr (k, b)))).symm z) ∈ e.source :=
      fun b z hz => hsrc.symm ▸ (hring b z (hzn z hz).1 (hzn z hz).2).1
    have h4t : ∀ z ∈ ring, 4 * ‖t‖ < ‖z - δ‖ ^ 2 := fun z hz => by
      rw [← hw1, ← hw2]
      exact four_norm_lt_sub_sq hw k (hzn z hz).1
    set A : ℂ → ℂ := fun z => neckRoot (z - δ) t
    set B : ℂ → ℂ := fun z => t / neckRoot (z - δ) t
    have hcases : ∀ b, ∀ z ∈ ring, u b z = A z ∨ u b z = B z := fun b z hz => by
      have h0 : e (Φ ((F.coord (.inl (.inr (k, b)))).symm z)) ≠ 0 := by
        have := e.map_source (hmemS b z hz)
        rw [htgt] at this
        exact this.1
      have h1 := heq _ (hsrc ▸ hmemS b z hz : Φ ((F.coord (.inl (.inr (k, b)))).symm z) ∈
        F.sitePart f r R η h G neck cap (.inr (.inl k)))
      rw [(hring b z (hzn z hz).1 (hzn z hz).2).2, hmid, hsq] at h1
      have hu0 : u b z ≠ 0 := div_ne_zero h0 hF.scale_ne_zero
      have hue : u b z + t / u b z = z - δ := by
        simp only [u]
        refine mul_left_cancel₀ hF.scale_ne_zero ?_
        rw [mul_add, mul_div_cancel₀ _ hF.scale_ne_zero,
          show ∀ E : ℂ, r * (t / (E / r)) = r ^ 2 * t / E from fun E => by
            rw [div_div_eq_mul_div]; ring]
        linear_combination -h1
      have hN := neckRoot_add_div (h4t z hz)
      have hN0 := neckRoot_ne_zero (h4t z hz)
      have : (u b z - A z) * (u b z * A z - t) = 0 := by
        have e1 : u b z + t / u b z = A z + t / A z := hue.trans hN.symm
        linear_combination (u b z * A z) * e1 - A z * div_mul_cancel₀ t hu0 +
          u b z * div_mul_cancel₀ t hN0
      rcases mul_eq_zero.1 this with h' | h'
      · exact Or.inl (sub_eq_zero.1 h')
      · exact Or.inr (eq_div_of_mul_eq hN0 (sub_eq_zero.1 h'))
    have hAB : ∀ z ∈ ring, A z ≠ B z := fun z hz he' => by
      have hlt := norm_lt_norm_neckRoot_sq (h4t z hz)
      rw [eq_div_iff (neckRoot_ne_zero (h4t z hz))] at he'
      have hn := congrArg norm he'
      rw [norm_mul, ← sq] at hn
      exact hlt.ne hn.symm
    have hAc : ContinuousOn A ring := fun z hz =>
      ((analyticAt_neckRoot (h4t z hz)).continuousAt.comp
      (f := fun z => (z - δ, t)) ((continuousAt_id.sub continuousAt_const).prodMk
        continuousAt_const)).continuousWithinAt
    have hBc : ContinuousOn B ring :=
      continuousOn_const.div hAc fun z hz => neckRoot_ne_zero (h4t z hz)
    have hconn := Necks.isPreconnected_ring (0 : ℂ) zero_le_one 2
    have hside : ∀ b, EqOn (u b) A ring ∨ EqOn (u b) B ring := fun b =>
      eqOn_or_eqOn_of_isPreconnected hconn ((e.continuousOn.comp (hF.continuousOn_lift _)
        (hmemS b)).div_const r) hAc hBc hAB (hcases b)
    have hdiff : ∀ z ∈ ring, u false z ≠ u true z := fun z hz he' => by
      have hzR : ‖z‖ ≤ R := (hzn z hz).2.le.trans hF.forms.two_lt.le
      have h1 := e.injOn (hmemS false z hz) (hmemS true z hz)
        ((div_left_inj' hF.scale_ne_zero).1 he')
      have hU := fun b => hF.subset
        (hF.symm_mem_outside (s := .inl (.inr (k, b))) hzR (by linarith [(hzn z hz).1]))
      have h2 := (hF.forms.eq_of_symm_eq hzR hzR (hF.injOn (hU false) (hU true) h1)).1
      simp at h2
    -- orient the chart so that the first collar is the large root
    obtain ⟨σ, hσ, hσA, hσB⟩ : ∃ σ : ℂ → ℂ, (σ = id ∨ σ = fun v => t / v) ∧
        (∀ z ∈ ring, u false z = σ (A z)) ∧ ∀ z ∈ ring, u true z = σ (B z) := by
      rcases hside false with hf | hf
      · refine ⟨id, Or.inl rfl, hf, fun z hz => (hcases true z hz).resolve_left fun h' =>
          hdiff z hz ((hf hz).trans h'.symm)⟩
      · refine ⟨fun v => t / v, Or.inr rfl, hf, fun z hz => ?_⟩
        rw [(hcases true z hz).resolve_right fun h' => hdiff z hz ((hf hz).trans h'.symm)]
        simp only [B]
        rw [div_div_cancel₀ ht0]
    have hσne : ∀ v : ℂ, v ≠ 0 → σ v ≠ 0 ∧ σ (σ v) = v ∧ σ v + t / σ v = v + t / v := by
      intro v hv
      rcases hσ with rfl | rfl
      · exact ⟨hv, rfl, rfl⟩
      · exact ⟨div_ne_zero ht0 hv, div_div_cancel₀ ht0, by rw [div_div_cancel₀ ht0]; ring⟩
    have hdom : ∀ v : ℂ, v ∈ pieceDom w (.inr (k, false)) ↔ v ≠ 0 ∧ r * σ v ∈ e.target := by
      intro v
      rw [htgt, mem_pieceDom]
      simp only [pieceRoom, pieceRadius, hw1, hw2, ht0, false_or, and_true, mem_ofPred_eq,
        mem_ball_iff_norm]
      refine and_congr_right fun hv => ?_
      obtain ⟨h0, -, hsum⟩ := hσne v hv
      rw [hmid, hsq, show a + r * δ + r * σ v + r ^ 2 * t / (r * σ v) - a =
        r * (σ v + t / σ v + δ) by field_simp; ring, hsum, norm_mul,
        show F.siteScale r (.inr (.inl k)) = ‖r‖ * 2 from mul_comm _ _,
        mul_lt_mul_iff_of_pos_left hr]
      exact ⟨fun h' => ⟨mul_ne_zero hF.scale_ne_zero h0, h'⟩, fun h' => h'.2⟩
    have hempty : pieceDom w (.inr (k, true)) = ∅ := eq_empty_of_forall_notMem fun v hv => by
      simp [mem_pieceDom, pieceRoom, hw2, ht0] at hv
    refine ⟨fun _ v => e.symm (r * σ v), ⟨fun p' h' => ?_, fun p' h' => ?_, fun p' h' v hv => ?_,
      fun p' p'' h' h'' hne' => ?_, fun y hy => ?_, fun p' h' v hv => ?_, fun s h' z hz hz' => ?_⟩,
      fun h0 => absurd h0 ht0⟩
    · obtain ⟨_ | _, rfl⟩ := hcut p' h'
      · refine ((contMDiffOn_symm_of_mem_maximalAtlas heat).mdifferentiableOn (n := ω)
          (by simp)).comp (mdifferentiableOn_iff_differentiableOn.2 ?_)
            fun v hv => ((hdom v).1 hv).2
        rcases hσ with rfl | rfl
        · exact (differentiable_id.const_mul r).differentiableOn
        · exact ((differentiableOn_const t).div differentiableOn_id
            fun v hv => ((hdom v).1 hv).1).const_mul r
      · rw [hempty]
        exact fun v hv => hv.elim
    · obtain ⟨_ | _, rfl⟩ := hcut p' h'
      · intro v hv v' hv' he'
        have h1 := mul_left_cancel₀ hF.scale_ne_zero
          (e.symm.injOn ((hdom v).1 hv).2 ((hdom v').1 hv').2 he')
        rw [← (hσne v ((hdom v).1 hv).1).2.1, h1, (hσne v' ((hdom v').1 hv').1).2.1]
      · rw [hempty]
        exact injOn_empty _
    · obtain ⟨_ | _, rfl⟩ := hcut p' h'
      · exact hsrc ▸ e.map_target ((hdom v).1 hv).2
      · rw [hempty] at hv
        exact hv.elim
    · obtain ⟨b, rfl⟩ := hcut p' h'
      obtain ⟨b', rfl⟩ := hcut p'' h''
      cases b <;> cases b' <;> first
        | exact absurd rfl hne'
        | simp [hempty]
    · have hys : y ∈ e.source := hsrc.symm ▸ hy
      have h0 : e y / r ≠ 0 := by
        have := e.map_source hys
        rw [htgt] at this
        exact div_ne_zero this.1 hF.scale_ne_zero
      obtain ⟨h1, h2, -⟩ := hσne _ h0
      have hback : r * σ (σ (e y / r)) = e y := by
        rw [h2, mul_div_cancel₀ _ hF.scale_ne_zero]
      exact ⟨.inr (k, false), rfl, σ (e y / r),
        (hdom _).2 ⟨h1, by rw [hback]; exact e.map_source hys⟩,
        (congrArg e.symm hback).trans (e.left_inv hys)⟩
    · obtain ⟨_ | _, rfl⟩ := hcut p' h'
      · obtain ⟨hv0, hvt⟩ := (hdom v).1 hv
        obtain ⟨h0, -, hsum⟩ := hσne v hv0
        rw [heq _ (hsrc ▸ e.map_target hvt), e.right_inv hvt, hmid, hsq]
        simp only [pieceFun, hw1, hw2]
        rw [show f (F.center (.inl (.inr (k, false)))) = a from rfl, ← hsum]
        field_simp
        ring
      · rw [hempty] at hv
        exact hv.elim
    · obtain ⟨b, rfl⟩ := hcut s h'
      have hzS : z ∈ ring :=
        ⟨mem_ball_zero_iff.2 hz', fun hle => hz.not_ge (mem_closedBall_zero_iff.1 hle)⟩
      change e.symm (r * σ (toPiece w (.inr (k, b)) z)) = _
      have hb : σ (toPiece w (.inr (k, b)) z) = u b z := by
        cases b
        · rw [hσA z hzS]
          simp [toPiece, A, hw1, hw2]
        · rw [hσB z hzS]
          simp [toPiece, B, hw1, hw2, ht0]
      rw [hb, mul_div_cancel₀ _ hF.scale_ne_zero, e.left_inv (hmemS b z hzS)]
  · -- a node that is kept
    have hnd : ¬Disjoint (neck k) (D.branchSet ∪ range D.mark) := fun hd => by
      obtain ⟨c, -, -, -, -, h'⟩ := (hM false).1
      exact Set.disjoint_left.1 hd (he ▸ Or.inl (h'.symm.subset rfl).1) (h'.symm.subset rfl).2
    choose O hO using fun b => (hM b).2
    have hptM : ∀ b, pt b ∈ M b := fun b => by
      obtain ⟨c, -, -, -, -, h'⟩ := (hM b).1
      exact (h'.symm.subset rfl).1
    choose e heat hsrc htgt heq using fun b => (hO b).exists_chart hF rfl
    have hMsub : ∀ b, M b ⊆ neck k := by
      rintro (_ | _)
      exacts [he ▸ subset_union_left, he ▸ subset_union_right]
    have hGpt : G (pt false) = G (pt true) := by
      obtain ⟨m, hm⟩ := hp
      rcases Sym2.eq_iff.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]
      exacts [hF.polar.2.2.2 m, (hF.polar.2.2.2 m).symm]
    set δ := (G (pt false) - a) / r
    have hδb : ∀ b, G (pt b) = a + r * δ := fun b => by
      have h0 : G (pt false) = a + r * δ := by
        rw [mul_div_cancel₀ _ hF.scale_ne_zero, add_sub_cancel]
      cases b
      exacts [h0, hGpt ▸ h0]
    refine ⟨δ, 0, ?_, by simpa using hη.le, iff_of_true rfl hnd, fun w hw hwk => ?_⟩
    · rw [norm_div, div_le_iff₀ hr]
      nlinarith [(hO false).norm_sub_le hF (hptM false)]
    have hw1 : (w.2.1 k).1 = δ := by rw [hwk]
    have hw2 : (w.2.1 k).2 = 0 := by rw [hwk]
    have hdom : ∀ b (v : ℂ), v ∈ pieceDom w (.inr (k, b)) ↔ a + r * (v + δ) ∈ (e b).target := by
      intro b v
      rw [htgt, mem_pieceDom]
      simp only [pieceRoom, pieceRadius, hw1, hw2, mem_ofPred_eq, true_or, true_and, zero_div,
        add_zero, mem_ball_iff_norm]
      rw [add_sub_cancel_left, norm_mul, mul_comm 2, mul_lt_mul_iff_of_pos_left hr]
    have hsplit : ∀ y ∈ F.sitePart f r R η h G neck cap (.inr (.inl k)),
        ∃ b, y ∈ (e b).source := fun y hy => by
      simp only [hsrc]
      rcases hy.1 with hy' | hy'
      · rw [← he] at hy'
        exact hy'.elim (fun h' => ⟨false, Or.inl h', hy.2⟩) fun h' => ⟨true, Or.inl h', hy.2⟩
      · obtain ⟨s, ⟨b, rfl⟩, hys⟩ := mem_iUnion₂.1 hy'
        exact ⟨b, Or.inr (mem_iUnion₂.2 ⟨_, rfl, hys⟩), hy.2⟩
    have hsubsrc : ∀ b, (e b).source ⊆ F.sitePart f r R η h G neck cap (.inr (.inl k)) := by
      intro b
      rw [hsrc]
      rintro y ⟨hy | hy, hv⟩
      · exact ⟨Or.inl (hMsub b hy), hv⟩
      · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
        rw [mem_singleton_iff] at hs
        exact ⟨Or.inr (mem_iUnion₂.2 ⟨s, hs ▸ ⟨b, rfl⟩, hys⟩), hv⟩
    have hsrcdisj : ∀ b b', b ≠ b' → Disjoint (e b).source (e b').source := fun b b' hbb => by
      have hmono := core_antitone (z := F.siteCoord) (show η / 8 ≤ η by linarith)
      have hdM' : Disjoint (M b) (M b') := by
        cases b <;> cases b' <;> first
          | exact absurd rfl hbb
          | exact hdM
          | exact hdM.symm
      have hcollar : ∀ c c', c ≠ c' → ∀ x, x ∈ (F.siteCoord (.inl (k, c))).symm ''
          (closedBall 0 ((2 + R) / 2) \ ball 0 η) → h x ∉ M c' := by
        intro c c' hcc x hx hxM
        obtain ⟨s, hs, _, ⟨v, hv, rfl⟩, he'⟩ := mem_iUnion₂.1 ((hO c').inter_core
          ⟨hxM, x, IsPiece.collar_subset_core hF _ hx, rfl⟩)
        rw [mem_singleton_iff] at hs
        subst hs
        rw [mem_sphere_zero_iff_norm] at hv
        have hvR : ‖v‖ ≤ R := by linarith [hF.radii.1, hF.radii.2.1]
        have hx' := hF.injOn_core (hmono (hF.symm_mem_core hvR le_rfl fun _ _ => hv.ge))
          (hmono (IsPiece.collar_subset_core hF _ hx)) he'
        obtain ⟨z, hz, rfl⟩ := hx
        have h2 := (hF.forms.eq_of_symm_eq hvR
          ((mem_closedBall_zero_iff.1 hz.1).trans hF.radii.2.1.le) hx').1
        simp at h2
        exact hcc h2.symm
      rw [hsrc, hsrc, Set.disjoint_left]
      rintro y ⟨hy | hy, -⟩ ⟨hy' | hy', -⟩
      · exact Set.disjoint_left.1 hdM' hy hy'
      · obtain ⟨s, rfl, x, hx, rfl⟩ := mem_iUnion₂.1 hy'
        exact hcollar b' b hbb.symm x hx hy
      · obtain ⟨s, rfl, x, hx, rfl⟩ := mem_iUnion₂.1 hy
        exact hcollar b b' hbb x hx hy'
      · obtain ⟨s, rfl, x, hx, rfl⟩ := mem_iUnion₂.1 hy
        obtain ⟨s', rfl, x', hx', he'⟩ := mem_iUnion₂.1 hy'
        obtain rfl := hF.injOn_core (hmono (IsPiece.collar_subset_core hF _ hx'))
          (hmono (IsPiece.collar_subset_core hF _ hx)) he'
        obtain ⟨z, hz, rfl⟩ := hx'
        obtain ⟨z', hz', he''⟩ := hx
        have h2 := (hF.forms.eq_of_symm_eq ((mem_closedBall_zero_iff.1 hz'.1).trans hF.radii.2.1.le)
          ((mem_closedBall_zero_iff.1 hz.1).trans hF.radii.2.1.le) he'').1
        exact hbb (by simpa using h2)
    let ψ : Cut F.crit C.nodes → ℂ → D.carrier := fun p' v =>
      Sum.elim (fun _ => pt false) (fun kb => (e kb.2).symm (a + r * (v + δ))) p'
    refine ⟨ψ, ⟨fun p' h' => ?_, fun p' h' => ?_, fun p' h' v hv => ?_,
      fun p' p'' h' h'' hne' => ?_, fun y hy => ?_, fun p' h' v hv => ?_, fun s h' z hz hz' => ?_⟩,
      fun _ => ?_⟩
    · obtain ⟨b, rfl⟩ := hcut p' h'
      exact ((contMDiffOn_symm_of_mem_maximalAtlas (heat b)).mdifferentiableOn (n := ω)
        (by simp)).comp (((differentiable_id.add_const δ).const_mul r).const_add
          a).mdifferentiable.mdifferentiableOn fun v hv => (hdom b v).1 hv
    · obtain ⟨b, rfl⟩ := hcut p' h'
      exact fun v hv v' hv' he' => add_right_cancel (mul_left_cancel₀ hF.scale_ne_zero
        (add_left_cancel ((e b).symm.injOn ((hdom b v).1 hv) ((hdom b v').1 hv') he')))
    · obtain ⟨b, rfl⟩ := hcut p' h'
      exact hsubsrc b ((e b).map_target ((hdom b v).1 hv))
    · obtain ⟨b, rfl⟩ := hcut p' h'
      obtain ⟨b', rfl⟩ := hcut p'' h''
      refine (hsrcdisj b b' fun hbb => hne' (by rw [hbb])).mono ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        exact (e b).map_target ((hdom b v).1 hv)
      · rintro _ ⟨v, hv, rfl⟩
        exact (e b').map_target ((hdom b' v).1 hv)
    · obtain ⟨b, hb⟩ := hsplit y hy
      have hval : a + r * ((e b y - a) / r - δ + δ) = e b y := by
        rw [sub_add_cancel, mul_div_cancel₀ _ hF.scale_ne_zero, add_sub_cancel]
      exact ⟨.inr (k, b), rfl, (e b y - a) / r - δ,
        (hdom b _).2 (by rw [hval]; exact (e b).map_source hb),
        (congrArg (e b).symm hval).trans ((e b).left_inv hb)⟩
    · obtain ⟨b, rfl⟩ := hcut p' h'
      change G ((e b).symm (a + r * (v + δ))) = _
      rw [← heq b, (e b).right_inv ((hdom b v).1 hv)]
      simp only [pieceFun, hw1, hw2, zero_div, add_zero]
      rfl
    · obtain ⟨b, rfl⟩ := hcut s h'
      obtain ⟨hmem, hGz⟩ := hring b z hz hz'
      have hlift : Φ ((F.coord (.inl (.inr (k, b)))).symm z) ∈ (e b).source := by
        rw [hsrc]
        have hsub := IsPiece.liftRing_subset (M := M b) hF
          (Set.mem_singleton (Sum.inl (k, b) : (Fin C.nodes × Bool) ⊕ Fin n))
        refine ⟨hsub (mem_image_of_mem Φ
          (mem_image_of_mem _ ⟨mem_ball_zero_iff.2 hz', fun hle => ?_⟩)), hmem.2⟩
        rw [mem_closedBall_zero_iff] at hle
        linarith
      simp only [ψ, pieceSource, toPiece, hw1, hw2, decide_true, Bool.and_true, ne_eq, not_true,
        and_false, if_false, neckRoot_zero, Sum.elim_inr, sub_add_cancel]
      rw [← hGz, ← heq b, (e b).left_inv hlift]
    · have h0 : ∀ b, ψ (.inr (k, b)) 0 = pt b := fun b => by
        have hs : pt b ∈ (e b).source := by
          rw [hsrc]
          refine ⟨Or.inl (hptM b), ?_⟩
          rw [mem_preimage, mem_ball_iff_norm]
          nlinarith [(hO b).norm_sub_le hF (hptM b)]
        change (e b).symm (a + r * (0 + δ)) = pt b
        rw [zero_add, ← hδb b, ← heq b, (e b).left_inv hs]
      rw [h0, h0]
      exact ⟨hp, hMsub false (hptM false)⟩

/-- **The disc at a mark**, with a small coordinate for the mark. -/
theorem exists_mark_chart (i : Fin n) :
    ∃ (e : OpenPartialHomeomorph D.carrier ℂ) (ξ : ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.carrier ∧
      e.source = F.sitePart f r R η h G neck cap (.inr (.inr i)) ∧
      e.target = ball (F.siteValue f (.inr (.inr i))) (2 * ‖r‖) ∧ (∀ y, e y = G y) ∧
      ‖ξ‖ ≤ 3 * η ∧ D.mark i ∈ e.source ∧ G (D.mark i) = F.siteValue f (.inr (.inr i)) + r * ξ := by
  have hr := norm_pos_iff.2 hF.scale_ne_zero
  obtain ⟨O, hO⟩ := hF.isPiece_cap i
  obtain ⟨e, he, hsrc, htgt, heq⟩ := hO.exists_chart hF rfl
  have hmark : D.mark i ∈ cap i := by
    obtain ⟨c, -, -, -, -, h'⟩ := hF.isCap i
    exact (h'.symm.subset rfl).1
  have hb := hO.norm_sub_le hF hmark
  refine ⟨e, (G (D.mark i) - F.siteValue f (.inr (.inr i))) / r, he, hsrc, htgt, heq, ?_,
    hsrc.symm ▸ ⟨Or.inl hmark, ?_⟩, ?_⟩
  · rw [norm_div, div_le_iff₀ hr]
    nlinarith [hF.pos]
  · rw [mem_preimage, mem_ball_iff_norm]
    nlinarith [hF.small]
  · rw [mul_div_cancel₀ _ hF.scale_ne_zero, add_sub_cancel]

end Follows

end StableMappingClass.Moduli.CoverDiscs
