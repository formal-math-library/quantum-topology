import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Euler
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.Caps
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdTwo

/-!
# The Euler characteristic across a disc cut

In a meridian chart the zeros of a function are a cylinder, and those of its cut two discs. So
when both are seen in a set that holds the chart, the space splits as the same part off the slab
with an annulus in one case and with two discs in the other, over two annuli.

## Main results

* `Canon.Chartwise.IsMeridianChart.exists_cutCover`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] {τ s : ℝ}

/-- A part of the source of a chart has the Euler characteristic of its image. -/
private theorem hasEulerChar_image {e : OpenPartialHomeomorph (ℂ × ℝ) N} {A : Set (ℂ × ℝ)}
    (hA : A ⊆ e.source) {k : ℤ} (hk : HasEulerChar A k) : HasEulerChar ↥(e '' A) k := by
  have htgt : ∀ x : ↥(e '' A), (x : N) ∈ e.target ∧ e.symm (x : N) ∈ A := by
    rintro ⟨_, p, hp, rfl⟩
    exact ⟨e.map_source (hA hp), by rw [e.left_inv (hA hp)]; exact hp⟩
  let φ : ↥A ≃ₜ ↥(e '' A) :=
    { toFun := fun p => ⟨e p.1, mem_image_of_mem e p.2⟩
      invFun := fun x => ⟨e.symm x.1, (htgt x).2⟩
      left_inv := fun p => Subtype.ext (e.left_inv (hA p.2))
      right_inv := fun x => Subtype.ext (e.right_inv (htgt x).1)
      continuous_toFun := (e.continuousOn.comp_continuous continuous_subtype_val
        fun p => hA p.2).subtype_mk _
      continuous_invFun := (e.continuousOn_symm.comp_continuous continuous_subtype_val
        fun x => (htgt x).1).subtype_mk _ }
  exact hk.of_homeomorph φ

/-- The round cylinder over a contractible set of heights has Euler characteristic `0`. -/
private theorem hasEulerChar_cylinder {J : Set ℝ} [ContractibleSpace J] :
    HasEulerChar ↥(sphere (0 : ℂ) 1 ×ˢ J) 0 :=
  ((hasEulerChar_circle.of_homeomorph (Homeomorph.setCongr rfl :
    Circle ≃ₜ ↥(sphere (0 : ℂ) 1))).prod_contractible (Y := J)).of_homeomorph
      (Homeomorph.Set.prod _ _).symm

/-- The zeros of the model in the box beside the disc on the side `s`. -/
private def capPiece (τ s : ℝ) : Set (ℂ × ℝ) :=
  {p ∈ ball (0 : ℂ) (1 + 2 * τ) ×ˢ Ioo (-(2 * τ)) (2 * τ) | handleModel τ p = 0 ∧ 0 < s * p.2}

private theorem capPiece_spec (hτ : 0 < τ) (hs : s = 1 ∨ s = -1) {p : ℂ × ℝ}
    (hp : p ∈ capPiece τ s) : ‖p.1‖ ≤ 1 ∧ s * p.2 < 2 * τ ∧
      (s * p.2 ≤ τ → s * p.2 = handleHeight τ p.1) ∧ (τ ≤ s * p.2 → ‖p.1‖ = 1) := by
  obtain ⟨⟨-, ht⟩, h0, hpos⟩ := hp
  have habs : |p.2| = s * p.2 := by
    rcases hs with rfl | rfl
    · rw [one_mul] at hpos ⊢
      exact abs_of_pos hpos
    · rw [neg_one_mul] at hpos ⊢
      exact abs_of_neg (neg_pos.1 hpos)
  have hw : ‖p.1‖ ≤ 1 := by
    have h := handleModel_le τ p
    rw [h0] at h
    nlinarith [norm_nonneg p.1]
  refine ⟨hw, ?_, fun hle => ?_, fun hge => ?_⟩
  · rw [← habs]
    exact abs_lt.2 ht
  · rw [← habs] at hle ⊢
    exact (handleModel_eq_zero_iff hτ hw hle).1 h0
  · rw [← habs] at hge
    rw [handleModel_of_le hτ hge] at h0
    nlinarith [norm_nonneg p.1]

/-- A piece of the cut in the box is an open disc. -/
private def capPieceHomeomorph (hτ : 0 < τ) (hs : s = 1 ∨ s = -1) :
    ↥(capPiece τ s) ≃ₜ ↥(ball (0 : ℂ) (1 + τ)) where
  toFun p := ⟨(1 + max (s * p.1.2 - τ) 0) • p.1.1, by
    obtain ⟨hw, ht, -, -⟩ := capPiece_spec hτ hs p.2
    have h1 : max (s * p.1.2 - τ) 0 < τ := max_lt (by linarith) hτ
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg p.1.1, le_max_right (s * p.1.2 - τ) 0]⟩
  invFun q := ⟨((max 1 ‖(q : ℂ)‖)⁻¹ • (q : ℂ),
      s * (handleHeight τ ((max 1 ‖(q : ℂ)‖)⁻¹ • (q : ℂ)) + max (‖(q : ℂ)‖ - 1) 0)), by
    have hq := mem_ball_zero_iff.1 q.2
    set v := (max 1 ‖(q : ℂ)‖)⁻¹ • (q : ℂ)
    have hv : ‖v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
      exact le_max_right _ _
    obtain ⟨hH, hH'⟩ := handleHeight_mem hτ hv
    set t := handleHeight τ v + max (‖(q : ℂ)‖ - 1) 0
    have ht : 0 < t ∧ t < 2 * τ := ⟨add_pos_of_pos_of_nonneg hH (le_max_right _ _), by
      linarith [max_lt (show ‖(q : ℂ)‖ - 1 < τ by linarith) hτ]⟩
    have hst : |s * t| = t ∧ s * (s * t) = t := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos ht.1]
    refine ⟨⟨mem_ball_zero_iff.2 (by linarith), abs_lt.1 (by rw [hst.1]; exact ht.2)⟩, ?_,
      by rw [hst.2]; exact ht.1⟩
    rcases le_or_gt ‖(q : ℂ)‖ 1 with h | h
    · have ht' : t = handleHeight τ v := by simp [t, max_eq_right (sub_nonpos.2 h)]
      exact (handleModel_eq_zero_iff hτ (p := (v, s * t)) hv (by rw [hst.1, ht']; exact hH')).2
        (by rw [hst.1, ht'])
    · have hv1 : ‖v‖ = 1 := by
        simp only [v, max_eq_right h.le]
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
      rw [handleModel_of_le hτ (by rw [hst.1]; simp [t, handleHeight_of_norm_eq hv1])]
      simp [hv1]⟩
  left_inv := by
    rintro ⟨⟨w, t⟩, hp⟩
    obtain ⟨hw, -, hlo, hhi⟩ := capPiece_spec hτ hs hp
    have hss : ∀ r : ℝ, s * (s * r) = r := fun r => by rcases hs with rfl | rfl <;> simp
    apply Subtype.ext
    simp only
    rcases le_total (s * t) τ with h | h
    · have h1 : max (s * t - τ) 0 = 0 := max_eq_right (by linarith)
      rw [h1, add_zero, one_smul, max_eq_left hw, inv_one, one_smul,
        max_eq_right (sub_nonpos.2 hw), add_zero, ← hlo h, hss]
    · have hn := hhi h
      have h2 : max (s * t - τ) 0 = s * t - τ := max_eq_left (by linarith)
      have h3 : ‖(1 + (s * t - τ)) • w‖ = 1 + (s * t - τ) := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), hn, mul_one]
      rw [h2, h3, max_eq_right (by linarith), inv_smul_smul₀ (by linarith),
        handleHeight_of_norm_eq hn, max_eq_left (by linarith)]
      refine Prod.ext rfl ?_
      rw [show τ + (1 + (s * t - τ) - 1) = s * t by ring]
      exact hss t
  right_inv := by
    rintro ⟨q, hq⟩
    set v := (max 1 ‖q‖)⁻¹ • q
    have hv : ‖v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
      exact le_max_right _ _
    obtain ⟨-, hH⟩ := handleHeight_mem hτ hv
    have hss : ∀ r : ℝ, s * (s * r) = r := fun r => by rcases hs with rfl | rfl <;> simp
    apply Subtype.ext
    simp only
    rw [hss]
    rcases le_or_gt ‖q‖ 1 with h | h
    · rw [max_eq_right (sub_nonpos.2 h), add_zero, max_eq_right (by linarith), add_zero, one_smul,
        max_eq_left h, inv_one, one_smul]
    · have hv1 : ‖v‖ = 1 := by
        simp only [v, max_eq_right h.le]
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
      rw [handleHeight_of_norm_eq hv1, max_eq_left (sub_nonneg.2 h.le),
        max_eq_left (by linarith), show (1 : ℝ) + (τ + (‖q‖ - 1) - τ) = ‖q‖ by ring,
        max_eq_right h.le, smul_inv_smul₀ (by linarith)]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hv : Continuous fun q : ↥(ball (0 : ℂ) (1 + τ)) =>
        (max 1 ‖(q : ℂ)‖)⁻¹ • (q : ℂ) :=
      (Continuous.inv₀ (continuous_const.max (continuous_norm.comp continuous_subtype_val))
        fun q => (lt_max_of_lt_left one_pos).ne').smul continuous_subtype_val
    refine (hv.prodMk (continuous_const.mul ((continuousOn_handleHeight.comp_continuous hv
      fun q => ?_).add (by fun_prop)))).subtype_mk _
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_max_right _ _

variable [T2Space N] {e : OpenPartialHomeomorph (ℂ × ℝ) N} {f k : N → ℝ}
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- **The zeros before and after a disc cut.** In a set `A` that holds the chart, the zeros are
covered by two open sets: in the first they are the same before and after, in the second an
annulus before and two discs after, and in both two annuli. -/
theorem IsMeridianChart.exists_cutCover (he : IsMeridianChart f e) (hτ : 0 < τ)
    (hsrc : slab (2 * τ) ⊆ e.source) {A : Set N} (hA : e.target ⊆ A)
    (hk : ∀ p ∈ e.source, k (e p) = 0 ↔ handleModel τ p = 0)
    (hoff : ∀ x ∉ e '' slab τ, k x = 0 ↔ f x = 0) :
    ∃ U V : Set N, IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧ V ⊆ e.target ∧
      A ∩ k ⁻¹' {0} ∩ U = A ∩ f ⁻¹' {0} ∩ U ∧ HasEulerChar ↥(A ∩ f ⁻¹' {0} ∩ V) 0 ∧
      HasEulerChar ↥(A ∩ f ⁻¹' {0} ∩ (U ∩ V)) 0 ∧ HasEulerChar ↥(A ∩ k ⁻¹' {0} ∩ V) 2 ∧
      ∃ K₁ K₂, IsPreconnected K₁ ∧ IsPreconnected K₂ ∧ A ∩ k ⁻¹' {0} ∩ V = K₁ ∪ K₂ := by
  set W : Set (ℂ × ℝ) := ball 0 (1 + 2 * τ) ×ˢ Ioo (-(2 * τ)) (2 * τ)
  have hW : IsOpen W := isOpen_ball.prod isOpen_Ioo
  have hWs : W ⊆ e.source := fun p hp => hsrc
    ⟨ball_subset_closedBall hp.1, Ioo_subset_Icc_self hp.2⟩
  have hsub : slab τ ⊆ W := fun p hp =>
    ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp.1).trans_lt (by linarith)),
      Icc_subset_Ioo (by linarith) (by linarith) hp.2⟩
  have hV : IsOpen (e '' W) := e.isOpen_image_of_subset_source hW hWs
  set U : Set N := (e '' slab τ)ᶜ
  have hU : IsOpen U := ((isCompact_slab τ).image_of_continuousOn
    (e.continuousOn.mono (hsub.trans hWs))).isClosed.isOpen_compl
  have hUW : ∀ p ∈ W, e p ∈ U ↔ p ∉ slab τ := fun p hp => not_congr
    ⟨fun ⟨q, hq, hqp⟩ => e.injOn (hWs (hsub hq)) (hWs hp) hqp ▸ hq, fun h => ⟨p, h, rfl⟩⟩
  have hAW : ∀ p ∈ W, e p ∈ A := fun p hp => hA (e.map_source (hWs hp))
  have hfV : A ∩ f ⁻¹' {0} ∩ e '' W = e '' (sphere 0 1 ×ˢ Ioo (-(2 * τ)) (2 * τ)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨-, h0⟩, p, hp, rfl⟩
      exact ⟨p, ⟨mem_sphere_zero_iff_norm.2 ((he.eq_zero_iff p (hWs hp)).1 h0), hp.2⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hn := mem_sphere_zero_iff_norm.1 hp.1
      have hpW : p ∈ W := ⟨mem_ball_zero_iff.2 (by linarith), hp.2⟩
      exact ⟨⟨hAW p hpW, (he.eq_zero_iff p (hWs hpW)).2 hn⟩, p, hpW, rfl⟩
  set J : Set ℝ := Ioo τ (2 * τ) ∪ Ioo (-(2 * τ)) (-τ)
  have hfUV : A ∩ f ⁻¹' {0} ∩ (U ∩ e '' W) = e '' (sphere 0 1 ×ˢ J) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨-, h0⟩, hxU, p, hp, rfl⟩
      have hn := (he.eq_zero_iff p (hWs hp)).1 h0
      have ht : τ < |p.2| := not_le.1 fun h => (hUW p hp).1 hxU
        ⟨mem_closedBall_zero_iff.2 (by linarith), abs_le.1 h⟩
      refine ⟨p, ⟨mem_sphere_zero_iff_norm.2 hn, ?_⟩, rfl⟩
      rcases lt_abs.1 ht with h | h
      exacts [.inl ⟨h, hp.2.2⟩, .inr ⟨hp.2.1, by linarith⟩]
    · rintro _ ⟨p, ⟨hn, ht⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hn
      have hp2 : p.2 ∈ Ioo (-(2 * τ)) (2 * τ) ∧ τ < |p.2| := by
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨⟨by linarith, h2⟩, h1.trans_le (le_abs_self _)⟩
        · exact ⟨⟨h1, by linarith⟩, (lt_neg_of_lt_neg h2).trans_le (neg_le_abs _)⟩
      have hpW : p ∈ W := ⟨mem_ball_zero_iff.2 (by linarith), hp2.1⟩
      exact ⟨⟨hAW p hpW, (he.eq_zero_iff p (hWs hpW)).2 hn⟩,
        (hUW p hpW).2 fun h => (abs_le.2 h.2).not_gt hp2.2, p, hpW, rfl⟩
  have hkV : A ∩ k ⁻¹' {0} ∩ e '' W = e '' capPiece τ 1 ∪ e '' capPiece τ (-1) := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨⟨-, h0⟩, p, hp, rfl⟩
      have hm := (hk p (hWs hp)).1 h0
      rcases lt_trichotomy p.2 0 with h | h | h
      · exact .inr ⟨p, ⟨hp, hm, by linarith⟩, rfl⟩
      · exact absurd
          ((congrArg (handleModel τ) (Prod.ext rfl h.symm : (p.1, (0 : ℝ)) = p)).trans hm)
          (handleModel_neg p.1).ne
      · exact .inl ⟨p, ⟨hp, hm, by linarith⟩, rfl⟩
    all_goals
      rintro _ ⟨p, ⟨hp, hm, -⟩, rfl⟩
      exact ⟨⟨hAW p hp, (hk p (hWs hp)).2 hm⟩, p, hp, rfl⟩
  have hPs : ∀ r, capPiece τ r ⊆ e.source := fun r p hp => hWs hp.1
  have : ContractibleSpace ↥(ball (0 : ℂ) (1 + τ)) :=
    (convex_ball _ _).contractibleSpace (nonempty_ball.2 (by linarith))
  have hchi : ∀ r : ℝ, r = 1 ∨ r = -1 → HasEulerChar ↥(e '' capPiece τ r) 1 ∧
      IsPreconnected (e '' capPiece τ r) := fun r hr => by
    refine ⟨hasEulerChar_image (hPs r)
      (hasEulerChar_of_contractible.of_homeomorph (capPieceHomeomorph hτ hr).symm), ?_⟩
    refine IsPreconnected.image ?_ _ (e.continuousOn.mono (hPs r))
    have : PreconnectedSpace ↥(ball (0 : ℂ) (1 + τ)) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
    have := (isPreconnected_univ (α := ↥(ball (0 : ℂ) (1 + τ)))).image _
      ((capPieceHomeomorph hτ hr).symm.continuous.subtype_val).continuousOn
    rwa [image_univ, show range (fun q => ((capPieceHomeomorph hτ hr).symm q : ℂ × ℝ)) =
      capPiece τ r by rw [range_comp', (Homeomorph.surjective _).range_eq, image_univ,
        Subtype.range_coe]] at this
  refine ⟨U, e '' W, hU, hV, eq_univ_of_forall fun x => ?_, ?_, ?_, ?_, ?_, ?_, _, _,
    (hchi 1 (.inl rfl)).2, (hchi (-1) (.inr rfl)).2, hkV⟩
  · exact (em (x ∈ e '' slab τ)).symm.imp id fun h => image_mono hsub h
  · exact (image_mono hWs).trans e.image_source_eq_target.subset
  · ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact and_congr_left fun hx => and_congr_right fun _ => hoff x hx
  · have : ContractibleSpace ↥(Ioo (-(2 * τ)) (2 * τ)) :=
      (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.2 (by linarith))
    rw [hfV]
    exact hasEulerChar_image (fun p hp => hWs ⟨mem_ball_zero_iff.2 (by
      linarith [mem_sphere_zero_iff_norm.1 hp.1]), hp.2⟩) hasEulerChar_cylinder
  · have : ContractibleSpace ↥(Ioo τ (2 * τ)) :=
      (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.2 (by linarith))
    have : ContractibleSpace ↥(Ioo (-(2 * τ)) (-τ)) :=
      (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.2 (by linarith))
    rw [hfUV]
    refine hasEulerChar_image (fun p hp => hWs ⟨mem_ball_zero_iff.2 (by
      linarith [mem_sphere_zero_iff_norm.1 hp.1]), ?_⟩) ?_
    · rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    · simpa using ((hasEulerChar_circle.of_homeomorph (Homeomorph.setCongr rfl :
        Circle ≃ₜ ↥(sphere (0 : ℂ) 1))).prod_two (D := J) rfl (isOpen_Ioi (a := (0 : ℝ)))
          isOpen_Iio (fun t ht => show (0 : ℝ) < t by linarith [ht.1])
          (fun t ht => show t < 0 by linarith [ht.2])
          (disjoint_left.2 fun t (h : 0 < t) (h' : t < 0) => lt_asymm h h')).of_homeomorph
            (Homeomorph.Set.prod _ _).symm
  · rw [hkV]
    set X := e '' capPiece τ 1 ∪ e '' capPiece τ (-1)
    set U₁ := e '' (W ∩ {p | 0 < p.2})
    set U₂ := e '' (W ∩ {p | p.2 < 0})
    have hin : ∀ {p : ℂ × ℝ} {B : Set (ℂ × ℝ)}, p ∈ W → e p ∈ e '' (W ∩ B) → p ∈ B :=
      fun {p B} hp ⟨q, hq, hqp⟩ => e.injOn (hWs hq.1) (hWs hp) hqp ▸ hq.2
    have h1 : X ∩ U₁ = e '' capPiece τ 1 := by
      refine Subset.antisymm ?_ fun x ⟨p, hp, hx⟩ => ⟨.inl ⟨p, hp, hx⟩,
        p, ⟨hp.1, by simpa using hp.2.2⟩, hx⟩
      rintro x ⟨hx | ⟨p, hp, rfl⟩, hxU⟩
      · exact hx
      · have : 0 < p.2 := hin hp.1 hxU
        linarith [hp.2.2]
    have h2 : X ∩ U₂ = e '' capPiece τ (-1) := by
      refine Subset.antisymm ?_ fun x ⟨p, hp, hx⟩ => ⟨.inr ⟨p, hp, hx⟩,
        p, ⟨hp.1, by simpa using hp.2.2⟩, hx⟩
      rintro x ⟨⟨p, hp, rfl⟩ | hx, hxU⟩
      · have : p.2 < 0 := hin hp.1 hxU
        linarith [hp.2.2]
      · exact hx
    have h3 : X ∩ (U₁ ∩ U₂) = ∅ := eq_empty_of_forall_notMem fun x ⟨_, ⟨p, hp, hx⟩, hx₂⟩ => by
      subst hx
      exact lt_asymm (show 0 < p.2 from hp.2) (hin hp.1 hx₂)
    have : IsEmpty ↥(X ∩ (U₁ ∩ U₂)) := isEmpty_coe_sort.2 h3
    have hopen : ∀ B : Set (ℂ × ℝ), IsOpen B → IsOpen (e '' (W ∩ B)) := fun B hB =>
      e.isOpen_image_of_subset_source (hW.inter hB) (inter_subset_left.trans hWs)
    rw [show (2 : ℤ) = 1 + 1 - 0 by norm_num]
    exact HasEulerChar.of_split (A := X) (hopen _ (isOpen_lt continuous_const continuous_snd))
      (hopen _ (isOpen_lt continuous_snd continuous_const))
      (union_subset (h1.symm.subset.trans (inter_subset_right.trans subset_union_left))
        (h2.symm.subset.trans (inter_subset_right.trans subset_union_right)))
      (h1.symm ▸ (hchi 1 (.inl rfl)).1) (h2.symm ▸ (hchi (-1) (.inr rfl)).1)
      hasEulerChar_of_isEmpty

end Canon.Chartwise

end
