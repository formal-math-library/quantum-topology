import Canon.Other.Proofs.Lemmas.Knot.Alexander.TiltedGraph

/-!
# Capped pieces within a slab are roundable

A capped piece without circles, frozen and tilted, is a standard cap closed off by a graph over the
disc that is a surface of revolution near the rim, so it is roundable.

## Main results

* `Canon.Alexander.Slicing.Piece.isRoundable_capped_terminal`
-/

noncomputable section

open Set Filter Function Metric Bornology
open scoped Manifold ContDiff Topology

namespace Canon.Alexander.Slicing

variable {S : Set (ℂ × ℝ)} {D : Slicing S} {T : Set (ℂ × ℝ)} {j : Fin D.numCircles}

namespace SlabShear

variable {P : D.SlabShear T} {O : Fin D.numCircles}

/-- The rim is in the cap at the outer circle. -/
lemma rim_subset_capModel : P.rim O ⊆ P.frame O '' capModel (D.depth O) := by
  rintro _ ⟨⟨y, t⟩, ⟨hy, rfl : t = D.depth O⟩, rfl⟩
  refine ⟨_, ⟨le_rfl, ?_⟩, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hy
  rw [hy, one_pow, mul_div_assoc, div_self (D.depth_pos O).ne', capProfile_of_nonpos (by norm_num)]

/-- Frozen, the capped piece is the body with the cap at the outer circle. -/
lemma frozen_image_capped (hO : D.Borders T O) :
    P.frozen '' D.capped T = P.closedBody O ∪ P.frame O '' capModel (D.depth O) := by
  ext q
  rw [capped, image_union, image_iUnion, closedBody]
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (h | ⟨j, hj⟩)
    · exact Or.inl (Or.inl h)
    · obtain ⟨p, ⟨-, hp⟩, -⟩ := id hj
      have hb : D.Borders T j := hp.imp (fun h => h.1) fun h => h.1
      rw [P.image_frozen_caps hb] at hj
      rcases eq_or_ne j O with rfl | hne
      · exact Or.inr hj
      · exact Or.inl (Or.inr ⟨j, ⟨hb, hne⟩, hj⟩)
  · rintro ((h | ⟨j, ⟨hb, -⟩, hj⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨j, (P.image_frozen_caps hb).symm ▸ hj⟩
    · exact Or.inr ⟨O, (P.image_frozen_caps hO).symm ▸ h⟩

namespace Tilt

variable (τ : Tilt P O)

include τ

/-- The tilt keeps the cap at the outer circle. -/
lemma total_cap {q : ℂ × ℝ} (hq : q ∈ P.frame O '' capModel (D.depth O)) : τ.total q = q := by
  obtain ⟨⟨y, t⟩, ⟨ht, -⟩, rfl⟩ := hq
  replace ht : t ≤ D.depth O := ht
  by_cases h : ∃ k, D.Borders T k ∧ (P.frame O (y, t)).1 ∈ τ.support 3 k
  · obtain ⟨k, hk, hm⟩ := h
    have hd := D.depth_pos k
    have hw := D.width_pos
    have hgap := P.gap
    have hz : D.amount O k ((P.frame k).symm (P.frame O (y, t))).2 = 0 := by
      refine amount_eq_zero ?_
      rcases eq_or_ne k O with rfl | hne
      · rw [(P.frame k).symm_apply_apply]
        exact Or.inr (Or.inl ⟨rfl, ht⟩)
      · show D.width ≤ D.side T k * (D.height O + D.side T O * t - D.height k) ∨ _ ∨
          D.side T k * (D.height O + D.side T O * t - D.height k) ≤ _
        have hdO := D.depth_le O
        rcases P.side_of_borders hk with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;>
          rcases P.side_of_borders τ.borders_outer with ⟨e3, e4, -⟩ | ⟨e3, e4, -⟩ <;>
          simp only [e1, e2, e3, e4] <;>
          first
            | exact Or.inr (Or.inr (by
                linarith [τ.depth_le_of_height_eq hk hne (e2.trans e4.symm)]))
            | exact Or.inl (by linarith)
    rw [τ.total_near k hk _ hm, τ.push_apply, hz, mul_zero, zero_mul, add_zero, one_smul,
      Prod.mk.eta, (P.frame k).apply_symm_apply]
  · exact τ.total_far _ fun k hk h' => h ⟨k, hk, τ.support_two_subset k h'⟩

/-- The tilt takes the frozen capped piece to the tilted body with the cap. -/
lemma total_frozen_capped : τ.total '' (P.frozen '' D.capped T) =
    τ.total '' P.body O ∪ P.frame O '' capModel (D.depth O) := by
  rw [frozen_image_capped τ.borders_outer, image_union]
  have hfix : τ.total '' (P.frame O '' capModel (D.depth O)) =
      P.frame O '' capModel (D.depth O) := by
    ext q
    exact ⟨fun ⟨p, hp, e⟩ => e ▸ (τ.total_cap hp).symm ▸ hp, fun h => ⟨q, h, τ.total_cap h⟩⟩
  rw [hfix]
  refine Subset.antisymm (union_subset ?_ subset_union_right)
    (union_subset_union_left _ (image_mono sdiff_subset))
  rintro _ ⟨q, hq, rfl⟩
  by_cases hr : q ∈ P.rim O
  · rw [τ.total_cap (rim_subset_capModel hr)]
    exact Or.inr (rim_subset_capModel hr)
  · exact Or.inl ⟨q, ⟨hq, hr⟩, rfl⟩

/-- Near the rim the tilted body is the tilted outer collar. -/
lemma exists_rim_radius : ∃ r < 1, ∀ p ∈ τ.total '' P.body O, r < ‖p.1‖ → ∃ t,
    t ∈ Ioc (D.depth O) (D.width / 2) ∧ p.2 = D.height O + D.side T O * t ∧
      ‖p.1‖ = 1 - τ.ε * expNegInvGlue (t - D.depth O) := by
  have hw := D.width_pos
  have hdO := D.depth_le O
  have hd := D.depth_pos O
  have hκ := τ.κ_pos
  set W : Set (ℂ × ℝ) := P.frame O '' ({y : ℂ | |‖y‖ - 1| < τ.κ} ×ˢ Iio (D.width / 2))
  have hW : IsOpen W := (P.frame O).toHomeomorph.isOpenMap _
    ((isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const).prod isOpen_Iio)
  have hrim : P.rim O ⊆ W := by
    rintro _ ⟨⟨y, t⟩, ⟨hy, rfl : t = D.depth O⟩, rfl⟩
    refine ⟨(y, D.depth O), ⟨?_, show D.depth O < D.width / 2 by linarith⟩, rfl⟩
    show |‖y‖ - 1| < τ.κ
    rw [mem_sphere_zero_iff_norm.1 hy, sub_self, abs_zero]
    exact hκ
  have hK : IsCompact (P.closedBody O \ W) := P.isCompact_closedBody.diff hW
  obtain ⟨r, hr, hsub⟩ := exists_lt_subset_ball
    ((hK.image (continuous_fst.comp τ.total.continuous)).isClosed) (x := (0 : ℂ)) (r := 1)
    (by
      rintro _ ⟨q, ⟨hq, hqW⟩, rfl⟩
      exact τ.total_fst_mem_ball ⟨hq, fun h => hqW (hrim h)⟩)
  refine ⟨r, hr, ?_⟩
  rintro _ ⟨q, hq, rfl⟩ hlt
  have hqW : q ∈ W := by
    by_contra hn
    exact not_lt.2 (mem_ball_zero_iff.1 (hsub ⟨q, ⟨hq.1, hn⟩, rfl⟩)).le hlt
  obtain ⟨⟨y, t⟩, ⟨hy : |‖y‖ - 1| < τ.κ, ht : t < D.width / 2⟩, rfl⟩ := hqW
  have hy3 : y ∈ D.supportShape O O (3 * τ.κ) := by
    rw [supportShape, if_pos rfl]
    exact le_of_lt (α := ℝ) (by linarith)
  have hO3 : (P.frame O (y, t)).1 ∈ τ.support 3 O := ⟨y, hy3, rfl⟩
  rcases P.body_cases hq with ⟨k, y', t', hk, hy', ht', hkO, e⟩ |
      ⟨k, y', t', hk, hkO, hy', -, -, e⟩ | hm
  · have hb : P.image O y = P.image k y' := (congrArg Prod.fst e :)
    obtain rfl : k = O := τ.eq_of_mem_support hk τ.borders_outer
      (τ.circle_mem_support (by norm_num) hy') ⟨y, hy3, hb⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((P.frame k).injective e)
    refine ⟨t, ⟨hkO rfl, ht.le⟩, ?_, ?_⟩
    · rw [τ.total_snd]
      rfl
    · rw [τ.total_near k hk _ hO3, (P.frame k).symm_apply_apply]
      show ‖P.image k (τ.push k (y, t)).1‖ = _
      rw [τ.image_outer, τ.push_apply, cutoff_eq_one τ.κ_pos (Or.inl hy'), mul_one, norm_smul, hy',
        mul_one, Real.norm_eq_abs, abs_of_pos, amount, if_pos rfl,
        farFactor_eq_one (by linarith), mul_one]
      · ring
      · have := τ.push_abs k y t
        rw [cutoff_eq_one τ.κ_pos (Or.inl hy'), mul_one] at this
        linarith [(abs_lt.1 this).1]
  · exact absurd (τ.eq_of_mem_support hk τ.borders_outer (τ.disc_mem_support (by norm_num) hkO hy')
      ⟨y, hy3, (congrArg Prod.fst e :)⟩) hkO
  · obtain ⟨-, t', e, ht', -⟩ := τ.middle_local hm τ.borders_outer hy3 rfl
    linarith [ht'.1, show t = t' from congrArg Prod.snd ((P.frame O).injective e)]

/-- The cap at the outer circle closed off by the tilted body is roundable. -/
lemma isRoundable_capped : IsRoundable (D.capped T) := by
  obtain ⟨F, hF, hbody⟩ := τ.exists_function
  obtain ⟨r, hr, hrim⟩ := τ.exists_rim_radius
  have hd := D.depth_pos O
  have hdO := D.depth_le O
  set h := D.depth O with hh
  set σ := D.side T O
  have hσ : σ * σ = 1 := by simp only [σ]; unfold side; split_ifs <;> norm_num
  let Λ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    { toEquiv :=
        { toFun := fun p => (p.1, h / 2 * p.2)
          invFun := fun p => (p.1, p.2 / (h / 2))
          left_inv := fun p => by
            refine Prod.ext rfl ?_
            show h / 2 * p.2 / (h / 2) = p.2
            field_simp
          right_inv := fun p => by
            refine Prod.ext rfl ?_
            show h / 2 * (p.2 / (h / 2)) = p.2
            field_simp }
      contMDiff_toFun := (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff
      contMDiff_invFun := (contDiff_fst.prodMk (contDiff_snd.div_const _)).contMDiff }
  set Ξ := Λ.trans (P.frame O)
  have hΞ : ∀ x s, Ξ (x, s) = (x, D.height O + σ * (h / 2 * s)) := fun x s =>
    Prod.ext (τ.image_outer x) rfl
  set G : ℂ → ℝ := fun x => σ * (F x - D.height O) / (h / 2)
  have hFG : ∀ x, D.height O + σ * (h / 2 * G x) = F x := fun x => by
    have : h / 2 * G x = σ * (F x - D.height O) := by simp only [G]; field_simp
    rw [this, ← mul_assoc, hσ]
    ring
  have hG : ContDiffOn ℝ ∞ G (ball 0 1) :=
    (contDiffOn_const.mul (hF.sub contDiffOn_const)).div_const _
  have hmem : ∀ x ∈ ball (0 : ℂ) 1, (x, F x) ∈ τ.total '' P.body O := fun x hx => by
    rw [hbody]; exact ⟨hx, rfl⟩
  have hG2 : ∀ x ∈ ball (0 : ℂ) 1, 2 < G x := fun x hx => by
    obtain ⟨q, hq, e⟩ := hmem x hx
    have hq2 : q.2 = F x := (τ.total_snd q).symm.trans (congrArg Prod.snd e)
    have h1 : h < σ * (q.2 - D.height O) := τ.depth_lt_of_mem hq
    rw [hq2] at h1
    rw [lt_div_iff₀ (by linarith)]
    linarith
  set μ : ℝ → ℝ := fun s => (1 - τ.ε * expNegInvGlue (h * s / 2 - h)) ^ 2
  have hgle : ∀ z, expNegInvGlue z ≤ 1 := fun z => by
    rcases le_or_gt z 0 with hz | hz
    · rw [expNegInvGlue.zero_of_nonpos hz]; exact zero_le_one
    · rw [expNegInvGlue, if_neg (not_le.2 hz), Real.exp_le_one_iff, neg_nonpos]
      exact (inv_pos.2 hz).le
  have hlt1 : ∀ z, τ.ε * expNegInvGlue z < 1 := fun z =>
    ((mul_le_mul_of_nonneg_left (hgle z) τ.ε_pos.le).trans (mul_one _).le).trans_lt τ.ε_lt
  have hlin : ContDiff ℝ ∞ fun s => h * s / 2 - h :=
    ((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const
  have hμ : ContDiff ℝ ∞ μ :=
    (contDiff_const.sub (contDiff_const.mul (expNegInvGlue.contDiff.comp hlin))).pow 2
  have hμd : ∀ z, 2 < z → deriv μ z < 0 := fun z hz => by
    have hg : HasDerivAt (fun s => expNegInvGlue (h * s / 2 - h))
        (deriv expNegInvGlue (h * z / 2 - h) * (h * 1 / 2)) z :=
      (((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)) _).hasDerivAt.comp
        (h := fun s => h * s / 2 - h) z
        ((((hasDerivAt_id z).const_mul h).div_const 2).sub_const h)
    have hμ' : HasDerivAt μ ((2 : ℕ) * (1 - τ.ε * expNegInvGlue (h * z / 2 - h)) ^ (2 - 1) *
        -(τ.ε * (deriv expNegInvGlue (h * z / 2 - h) * (h * 1 / 2)))) z :=
      ((hg.const_mul τ.ε).const_sub 1).pow 2
    rw [hμ'.deriv]
    have hp := deriv_expNegInvGlue_pos (x := h * z / 2 - h) (by nlinarith)
    have h1 := hlt1 (h * z / 2 - h)
    rw [pow_one]
    exact mul_neg_of_pos_of_neg (by push_cast; linarith)
      (neg_neg_of_pos (mul_pos τ.ε_pos (mul_pos hp (by linarith))))
  have hcap : Ξ '' capBelow 2 = P.frame O '' capModel h := by
    have : Λ '' capBelow 2 = capModel h := by
      ext ⟨x, t⟩
      constructor
      · rintro ⟨⟨a, s⟩, ⟨hs : s ≤ 2, he : ‖a‖ ^ 2 = capProfile (2 - s)⟩, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (a, h / 2 * s) = (x, t) from e)
        refine ⟨by nlinarith, ?_⟩
        show ‖a‖ ^ 2 = capProfile (2 - 2 * (h / 2 * s) / h)
        rw [he, show 2 * (h / 2 * s) / h = s by field_simp]
      · rintro ⟨ht : t ≤ h, he : ‖x‖ ^ 2 = capProfile (2 - 2 * t / h)⟩
        refine ⟨(x, 2 * t / h), ⟨?_, he⟩, Prod.ext rfl ?_⟩
        · show 2 * t / h ≤ 2
          rw [div_le_iff₀ hd]; linarith
        · show h / 2 * (2 * t / h) = t
          field_simp
    rw [← this, ← image_comp]
    rfl
  have hgraph : Ξ '' {p : ℂ × ℝ | p.1 ∈ ball 0 1 ∧ p.2 = G p.1} = τ.total '' P.body O := by
    rw [hbody]
    ext ⟨x, z⟩
    constructor
    · rintro ⟨⟨a, s⟩, ⟨ha, rfl : s = G a⟩, e⟩
      rw [hΞ, hFG] at e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨ha, rfl⟩
    · rintro ⟨hx, rfl : z = F x⟩
      exact ⟨(x, G x), ⟨hx, rfl⟩, by rw [hΞ, hFG]⟩
  refine IsRoundable.of_image ((P.frozen.trans τ.total).trans Ξ.symm) ?_
  have hR := isRoundable_cap_graph hG hG2 hμ (fun z => pow_pos (sub_pos.2 (hlt1 _)) 2)
    (fun z hz => by
      show (1 - τ.ε * expNegInvGlue (h * z / 2 - h)) ^ 2 = 1
      rw [expNegInvGlue.zero_of_nonpos (by nlinarith), mul_zero, sub_zero, one_pow])
    hμd (T := D.width / h) (by rw [lt_div_iff₀ hd]; linarith [D.width_pos]) hr fun x hx hrx => by
      obtain ⟨t, ht, ht2 : F x = D.height O + σ * t, hn⟩ := hrim _ (hmem x hx) hrx
      have hGx : G x = 2 * t / h := by
        simp only [G]
        rw [ht2, add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
        field_simp
      refine ⟨?_, ?_⟩
      · rw [hGx]
        exact div_le_div_of_nonneg_right (by linarith [ht.2]) hd.le
      · show ‖x‖ ^ 2 = (1 - τ.ε * expNegInvGlue (h * G x / 2 - h)) ^ 2
        rw [hn, hGx, show h * (2 * t / h) / 2 = t by field_simp]
  convert hR using 1
  refine (image_injective.2 Ξ.injective) ?_
  show Ξ '' _ = Ξ '' (capBelow 2 ∪ {p : ℂ × ℝ | p.1 ∈ ball 0 1 ∧ p.2 = G p.1})
  rw [image_union, hcap, hgraph, union_comm, ← τ.total_frozen_capped, ← image_comp, ← image_comp]
  exact image_congr fun p _ => Ξ.apply_symm_apply _

end Tilt

end SlabShear

/-- A capped piece without circles is roundable. -/
theorem Piece.isRoundable_capped_terminal (hT : D.Piece T) (h : ∀ j, ¬ D.circle j ⊆ T) :
    IsRoundable (D.capped T) := by
  obtain ⟨P₀⟩ := hT.exists_slabShear h
  obtain ⟨P, O, hO, hid, hball⟩ := P₀.exists_centred
  obtain ⟨τ⟩ := SlabShear.exists_tilt hO hid hball
  exact τ.isRoundable_capped

end Canon.Alexander.Slicing

end
