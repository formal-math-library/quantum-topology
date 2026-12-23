import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.FieldLevels
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LensLevels
import Canon.Lemmas.StatementNotions.PLLocalRelations.Proofs.SmallChanges

/-!
# Squeezing a part of a glued field along a lens

If a field on a ball is glued from several fields, and one of these is squeezed along a small lens
at the boundary, then the difference of the glued fields is a relation.

## Main results

* `PLBlob.IsLocalRelation.exists_isMeagre_lens`
-/

open Set Function PLTopology
open DefectTQFT (IsPiecewiseAffine)
open scoped Manifold

universe w

namespace PLBlob

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K]
  {U : ∀ B : Manifold (n + 1), B.IsBall → S.Field B.boundary → Submodule K (S.Field B →₀ K)}
  (hU : IsLocalRelation S U)
include hU

/-- Fields on a ball that differ by a relation below a generic level differ by a relation. -/
theorem IsLocalRelation.exists_finite_sub_mem {B : Manifold (n + 1)} (hB : B.IsBall) {F : B → ℝ}
    (hF : PL.IsPLMap 𝓘(ℝ, ℝ) F) : ∃ T : Set ℝ, T.Finite ∧ ∀ s ∉ T, ∀ y y' : S.Field B,
      IsRelatedBelow U F s y y' → S.bd y = S.bd y' ∧
        Finsupp.single y 1 - Finsupp.single y' 1 ∈ U B hB (S.bd y) := by
  obtain ⟨T, hT, h⟩ := exists_finite_isCover_level B hF
  refine ⟨T, hT, ?_⟩
  rintro s hs y y' ⟨L, R, i, c, hL, l, l', r, hi, hc, hl, hl', hr, hr', hll, hmem⟩
  obtain ⟨M, M', N, a, b, d, d', hcov, ha, hb⟩ := h s hs
  obtain ⟨e, rfl⟩ := IsPiece.exists_homeo ⟨hcov.isPL_left, hcov.injective_left, ha⟩ hi
  obtain ⟨e', rfl⟩ := IsPiece.exists_homeo ⟨hcov.isPL_right, hcov.injective_right, hb⟩ hc
  obtain ⟨Z, u, v, huv⟩ := exists_isSum M M'
  have huv' : Manifold.IsSum (u ∘ e) (v ∘ e') :=
    ⟨huv.isPL_left.comp e.isPL, huv.isPL_right.comp e'.isPL,
      huv.injective_left.comp (EquivLike.injective e),
      huv.injective_right.comp (EquivLike.injective e'), by
        rw [(EquivLike.surjective e).range_comp, (EquivLike.surjective e').range_comp]
        exact huv.isCompl_range⟩
  have h1 : (gluingOfCover huv hcov).proj ∘ u ∘ e = a ∘ e :=
    funext fun x ↦ gluingOfCover_proj_left huv hcov (e x)
  have h2 : (gluingOfCover huv hcov).proj ∘ v ∘ e' = b ∘ e' :=
    funext fun x ↦ gluingOfCover_proj_right huv hcov (e' x)
  exact hU.single_sub_single_mem hL hB (gluingOfCover huv hcov) huv' (h1 ▸ hi.injective)
    (h2 ▸ hc.injective) (h1 ▸ hl) (h2 ▸ hr) (h1 ▸ hl') (h2 ▸ hr') hll hmem

/-- **Squeezing along a small lens changes a glued field by a relation.** -/
theorem IsLocalRelation.exists_isMeagre_lens {B' B'' Z B : Manifold (n + 1)} {i : B' → Z}
    {j : B'' → Z} (hij : Manifold.IsSum i j) (h : GluingSequence Z B) (hB : B.IsBall)
    (C : BoundaryChart B') (b' : S.Field B'.boundary) :
    ∃ c₀ > 0, ∃ T : Set ℝ, IsMeagre T ∧ ∀ c ∉ T, ∀ (hc : 0 < c) (hc1 : c < 1), c < c₀ →
      ∀ x, S.bd x = b' → ∃ x', (C.lens hc hc1).IsSqueezed S x x' ∧ S.bd x' = b' ∧
        ∀ z z' y y' r, S.Restricts i z x → S.Restricts j z r → S.Restricts i z' x' →
          S.Restricts j z' r → S.Splits h y z → S.Splits h y' z' →
            S.bd y = S.bd y' ∧ Finsupp.single y 1 - Finsupp.single y' 1 ∈ U B hB (S.bd y) := by
  -- small balls around the centre of the chart and its image
  have h0 : (0 : Fin (n + 1) → ℝ) ∈ (halfBox n).carrier := mem_halfBox_iff.2 (by simp)
  set a := C.toFun ⟨0, h0⟩ with ha
  set q := h.proj (i a) with hq
  have hF : PL.IsPLMap 𝓘(ℝ, ℝ) fun v : B ↦ dist v q :=
    isPL_of_isPiecewiseAffine (Q := univ) (f := fun v ↦ ‖v - q.1‖)
      (isPiecewiseAffine_norm.comp (IsPiecewiseAffine.id.sub (.const _))) (mapsTo_univ _ _)
  obtain ⟨G, hG, hG0, hGpos, s₀, hs₀, hrel⟩ := hU.exists_isRelatedBelow h (i a) hF (dist_self q)
    fun v hv ↦ dist_pos.2 hv
  have hGi := isPLMap_comp hG hij.isPL_left
  obtain ⟨s₁, hs₁, hball⟩ := exists_isBall_sublevel hGi hG0 fun v hv ↦
    hGpos _ (hij.injective_left.ne hv)
  obtain ⟨s₂, hs₂, hfar⟩ := isCompact_univ.exists_forall_le' (f := G ∘ j)
    (hG.1.comp hij.isPL_right.continuous).continuousOn (a := 0) fun v _ ↦
      hGpos _ (IsSum.left_ne_right hij a v).symm
  obtain ⟨s₃, hs₃, h₀, h₁, h₂⟩ : ∃ s₃ > 0, s₃ ≤ s₀ ∧ s₃ ≤ s₁ ∧ s₃ ≤ s₂ :=
    ⟨min s₀ (min s₁ s₂), lt_min hs₀ (lt_min hs₁ hs₂), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨c₀, hc₀, hlens⟩ : ∃ c₀ > 0, ∀ u : halfBox n, ‖(u : Fin (n + 1) → ℝ)‖ < c₀ →
      G (i (C.toFun u)) < s₃ / 2 := by
    have hcont : Continuous fun u : halfBox n ↦ G (i (C.toFun u)) :=
      hG.1.comp (hij.isPL_left.continuous.comp C.isPL_toFun.continuous)
    obtain ⟨c₀, hc₀, h⟩ := Metric.eventually_nhds_iff.1 (hcont.continuousAt.eventually_lt_const
      (hG0.trans_lt (half_pos hs₃) : G (i (C.toFun ⟨0, h0⟩)) < s₃ / 2))
    exact ⟨c₀, hc₀, fun u hu ↦ h (by rwa [Subtype.dist_eq, dist_zero_right])⟩
  obtain ⟨H, hH, -, hAbove, -⟩ := C.exists_isAbove_lens
  obtain ⟨T, hT, hsq⟩ := HalfBicollar.exists_isMeagre_isSqueezed (Nat.lt_succ_self n) hH b'
  refine ⟨min c₀ (1 / 2), by positivity, T, hT, fun c hcT hc hc1 hcc x hx ↦ ?_⟩
  obtain ⟨x', hx', hxb⟩ := hsq c hcT _ _ (hAbove c hc hc1
    (by linarith [hcc.trans_le (min_le_right _ _)])) x hx
  refine ⟨x', hx', hxb, fun z z' y y' r hzx hzr hzx' hzr' hyz hyz' ↦ ?_⟩
  -- a generic level
  obtain ⟨T₁, hT₁, h₃⟩ := hrel z z' y y' hyz hyz'
  obtain ⟨T₂, hT₂, h₄⟩ := hU.exists_finite_sub_mem hB hF
  obtain ⟨T₃, hT₃, h₅⟩ := exists_finite_isPiece B' hGi
  obtain ⟨T₄, hT₄, h₆⟩ := exists_isMeagre_restricts hGi x
  obtain ⟨T₅, hT₅, h₇⟩ := exists_isMeagre_restricts hGi x'
  obtain ⟨s, hs, hsT⟩ := ((((hT₁.union hT₂.isMeagre).union hT₃.isMeagre).union hT₄).union
    hT₅).exists_mem_Ioo (half_lt_self hs₃)
  simp only [mem_union, not_or] at hsT
  obtain ⟨⟨⟨⟨hsT₁, hsT₂⟩, hsT₃⟩, hsT₄⟩, hsT₅⟩ := hsT
  have hs0 := (half_pos hs₃).trans hs.1
  refine h₄ s hsT₂ y y' (h₃ s ⟨⟨hs0, hs.2.trans_le h₀⟩, hsT₁⟩ ?_)
  obtain ⟨L, k, hL, hk⟩ := hball s ⟨hs0, hs.2.trans_le h₁⟩
  obtain ⟨-, R, m, hm⟩ := h₅ s hsT₃
  obtain ⟨l, hl⟩ := h₆ s hsT₄ _ _ (.inl hk)
  obtain ⟨l', hl'⟩ := h₇ s hsT₅ _ _ (.inl hk)
  obtain ⟨ξ, hξ⟩ := h₆ s hsT₄ _ _ (.inr hm)
  have hincl (d : (C.lens hc hc1).body) : G (i ((C.lens hc hc1).incl d)) < s :=
    (hlens _ ((norm_le_of_mem_lensSet d.2).trans_lt (hcc.trans_le (min_le_left _ _)))).trans hs.1
  have hk' (p) : G (i (k p)) ≤ s := hk.range_eq.subset (mem_range_self p)
  have hm' (p) : s ≤ G (i (m p)) := hm.range_eq.subset (mem_range_self p)
  have hj (p) : s < G (j p) := (hs.2.trans_le h₂).trans_le (hfar p trivial)
  -- the squeezed field is the same above the level
  obtain ⟨-, -, -, -, hpush, -⟩ := id hx'
  have hpm : (C.lens hc hc1).push ∘ m = m := funext fun p ↦ HalfBicollar.push_of_notMem _ <| by
    rintro ⟨d, hd⟩
    exact (hincl d).not_ge (hd ▸ hm' p)
  have hξ' : S.Restricts m x' ξ := hpm ▸ S.restricts_comp hpush hξ
  obtain ⟨V, u, v, huv⟩ := exists_isSum R B''
  obtain ⟨w, hw, hwu, hwv⟩ := IsSum.exists_desc huv (hij.isPL_left.comp hm.isPL) hij.isPL_right
  obtain ⟨ρ, hρu, hρv⟩ := S.exists_sum huv ξ r
  have hwu' : w ∘ u = i ∘ m := funext hwu
  have hwv' : w ∘ v = j := funext hwv
  -- below the level it is squeezed
  have hsql := hx'.restrict hk.isPL hk.injective (fun d ↦ hk.range_eq.superset (hincl d).le) hl hl'
  have hll := SystemOfFields.bd_eq_of_extendedIsotopic hsql.extendedIsotopic
  refine ⟨L, V, i ∘ k, w, hL, l, l', ρ, ⟨hij.isPL_left.comp hk.isPL,
    hij.injective_left.comp hk.injective, Subset.antisymm ?_ fun p hp ↦ ?_⟩,
    ⟨hw, fun p p' hpp ↦ ?_, Subset.antisymm ?_ fun p hp ↦ ?_⟩, S.restricts_comp hzx hl,
    S.restricts_comp hzx' hl',
    S.restricts_sum huv hρu hρv (hwu' ▸ S.restricts_comp hzx hξ) (hwv' ▸ hzr),
    S.restricts_sum huv hρu hρv (hwu' ▸ S.restricts_comp hzx' hξ') (hwv' ▸ hzr'), hll,
    hU.sub_mem hL hll.symm hsql.extendedIsotopic⟩
  · rintro _ ⟨p, rfl⟩
    exact hk' p
  · obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ := IsSum.exists_left_or_right hij p
    · obtain ⟨p, rfl⟩ := hk.range_eq.superset hp
      exact ⟨p, rfl⟩
    · exact absurd hp.out (hj p).not_ge
  · obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ := IsSum.exists_left_or_right huv p <;>
      obtain ⟨p', rfl⟩ | ⟨p', rfl⟩ := IsSum.exists_left_or_right huv p' <;>
        simp only [hwu, hwv] at hpp
    · exact congrArg u (hm.injective (hij.injective_left hpp))
    · exact absurd hpp (IsSum.left_ne_right hij _ _)
    · exact absurd hpp.symm (IsSum.left_ne_right hij _ _)
    · exact congrArg v (hij.injective_right hpp)
  · rintro _ ⟨p, rfl⟩
    obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ := IsSum.exists_left_or_right huv p
    · exact hwu p ▸ hm' p
    · exact hwv p ▸ (hj p).le
  · obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ := IsSum.exists_left_or_right hij p
    · obtain ⟨p, rfl⟩ := hm.range_eq.superset hp
      exact ⟨u p, hwu p⟩
    · exact ⟨v p, hwv p⟩

end PLBlob
