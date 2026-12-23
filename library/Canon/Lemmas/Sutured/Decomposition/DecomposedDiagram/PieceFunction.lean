/-
A function constant along the pieces in the complement of an adapted surface.
-/
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.Projection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The function on the pieces

The end function, cut off at one, is pulled back to the complement of the surface along the
pieces and extended by one to the points on no piece.  It is smooth, for near such a point the
pieces are near the lifted circles, where the end function is large.

## Main results

* `Sutured.BalancedDiagram.IsEndFunction.eventually_two_lt`
* `Sutured.BalancedDiagram.IsEndFunction.exists_pieceFunction`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace BalancedDiagram

variable {D : BalancedDiagram γ} {C : SurfaceCut D.Surface} {S : DecomposingSurface γ}

/-- A trajectory between two levels that are not extreme stays in the interior or in the
boundary. -/
theorem mem_interior_iff_of_reaches {q x : M} {t : ℝ} (h : CurveReaches D.field q t x)
    (hq : |D.height q| < 1) (hx : |D.height x| < 1) :
    q ∈ (𝓡∂ 3).interior M ↔ x ∈ (𝓡∂ 3).interior M := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hc
    exact D.isGradientLike.mem_interior_iff_of_abs_lt D.tori_eq_empty ht hc hq hx
  · rw [uIcc_of_ge ht] at hc
    exact (D.isGradientLike.mem_interior_iff_of_abs_lt D.tori_eq_empty ht hc hx hq).symm

namespace IsEndFunction

variable {ρ : C.Decomposed → ℝ} {L : C.Decomposed → ℝ → C.Decomposed} {E : C.Decomposed → M}
  (hE : D.IsEndFunction C ρ L E) (ha : D.IsAdaptedTo C S)

include hE ha

/-- **Near a point on no piece the pieces are far from the ends.** -/
theorem eventually_two_lt {x₀ : M} (hx₀ : x₀ ∈ (𝓡∂ 3).interior M \ S.carrier)
    (hno : ∀ z t, ¬ D.IsOnPiece C S z t x₀) :
    ∀ᶠ x in 𝓝 x₀, ∀ z t, D.IsOnPiece C S z t x → 2 < ρ z := by
  classical
  by_contra hcon
  rw [not_eventually] at hcon
  have hgl := D.isGradientLike
  have hρc : Continuous ρ := hE.contMDiff.continuous
  set Bad : Set M := {x | ∃ z t, D.IsOnPiece C S z t x ∧ ρ z ≤ 2}
  have hbad : ∃ᶠ x in 𝓝 x₀, x ∈ Bad := hcon.mono fun x hx => by
    push Not at hx
    obtain ⟨z, t, h, hz⟩ := hx
    exact ⟨z, t, h, hz⟩
  have hne : (𝓝 x₀ ⊓ 𝓟 Bad).NeBot := frequently_mem_iff_neBot.1 hbad
  have : Nonempty C.Decomposed := inferInstance
  choose! zs ts hp hρ using fun x (hx : x ∈ Bad) => hx
  let l : Ultrafilter M := Ultrafilter.of (𝓝 x₀ ⊓ 𝓟 Bad)
  have hl : (l : Filter M) ≤ 𝓝 x₀ ⊓ 𝓟 Bad := Ultrafilter.of_le _
  have hin : ∀ᶠ x in (l : Filter M), x ∈ Bad :=
    (le_inf_iff.1 hl).2 (mem_principal_self Bad)
  have hid : Tendsto id (l : Filter M) (𝓝 x₀) := (le_inf_iff.1 hl).1
  set qs : M → M := fun x => D.inclusion (C.proj (zs x))
  have hr : ∀ᶠ x in (l : Filter M), D.height (qs x) = 0 ∧
      CurveReaches D.field (qs x) (ts x) (id x) :=
    hin.mono fun x hx => ⟨(D.inclusion_mem_level _).2, (hp x hx).1⟩
  obtain ⟨q, hq⟩ := exists_tendsto_ultrafilter l qs
  have hq0 : D.height q = 0 := height_eq_zero_of_mem_closure (T := univ)
    (mem_closure_of_tendsto hq (.of_forall fun x => ⟨_, mem_univ _, rfl⟩))
  obtain ⟨B, hB⟩ := ha.exists_crossing_of_mem_closure
  have hbound : ∀ x ∈ Bad, C.proj (zs x) ∈ C.region →
      (zs x ∈ range C.liftA → ts x < B) ∧ (zs x ∈ range C.liftB → -B < ts x) := fun x hx hreg => by
    obtain ⟨T, hT, y, hy, hTy⟩ := hB _ (subset_closure ⟨_, hreg, rfl⟩)
    obtain ⟨h1, h2⟩ := (hp x hx).2.2 T y hy hTy
    exact ⟨fun h => (h1 h).trans_le hT.2, fun h => hT.1.trans_lt (h2 h)⟩
  -- the lifts near a circle
  have hlim : ∀ p₀, D.inclusion p₀ = q →
      Tendsto (fun x => C.proj (zs x)) (l : Filter M) (𝓝 p₀) := fun p₀ he =>
    D.isEmbedding.isInducing.tendsto_nhds_iff.2 (he ▸ hq)
  by_cases htop : Tendsto ts (l : Filter M) atTop
  · obtain ⟨-, p₀, hp₀, rfl⟩ := ha.isCrossingSide.exists_trace hr hq htop
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp₀
    have hpA : p₀ ∉ C.edgeA := disjoint_left.1 (ha.disjoint_upper k) hk
    have hW : Subtype.val '' {y : C.pieceB | 2 < ρ (C.liftB y)} ∈ 𝓝 p₀ :=
      (C.pieceB.isOpen.isOpenMap_subtype_val _ (isOpen_lt continuous_const
        (hρc.comp C.gluing.continuous_inr))).mem_nhds
        ⟨⟨p₀, hpA⟩, hE.two_lt_upper k _ ⟨⟨p₀, hpA⟩, hk, rfl⟩, rfl⟩
    obtain ⟨x, hx, ⟨y, hy, hxy⟩, hxB⟩ :=
      (hin.and (((hlim p₀ rfl).eventually hW).and (htop.eventually_ge_atTop B))).exists
    obtain ⟨y', hy'⟩ : zs x ∈ range C.liftB := by
      by_contra hn
      obtain ⟨hA, hreg⟩ := C.mem_range_liftA_of_notMem_range_liftB hn
      exact ((hbound x hx hreg).1 hA).not_ge hxB
    rw [← hy', C.proj_liftB] at hxy
    obtain rfl := Subtype.ext hxy
    have := hρ x hx
    rw [← hy'] at this
    exact absurd hy this.not_gt
  by_cases hbot : Tendsto ts (l : Filter M) atBot
  · obtain ⟨-, p₀, hp₀, rfl⟩ := ha.isCrossingSide_neg.exists_trace
      (hr.mono fun x h => ⟨neg_eq_zero.2 h.1, h.2.neg⟩) hq (tendsto_neg_atBot_atTop.comp hbot)
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp₀
    have hpB : p₀ ∉ C.edgeB := disjoint_left.1 (ha.disjoint_lower k) hk
    have hW : Subtype.val '' {y : C.pieceA | 2 < ρ (C.liftA y)} ∈ 𝓝 p₀ :=
      (C.pieceA.isOpen.isOpenMap_subtype_val _ (isOpen_lt continuous_const
        (hρc.comp C.gluing.continuous_inl))).mem_nhds
        ⟨⟨p₀, hpB⟩, hE.two_lt_lower k _ ⟨⟨p₀, hpB⟩, hk, rfl⟩, rfl⟩
    obtain ⟨x, hx, ⟨y, hy, hxy⟩, hxB⟩ :=
      (hin.and (((hlim p₀ rfl).eventually hW).and (hbot.eventually_le_atBot (-B)))).exists
    obtain ⟨y', hy'⟩ : zs x ∈ range C.liftA := by
      by_contra hn
      obtain ⟨hB', hreg⟩ := C.mem_range_liftB_of_notMem_range_liftA hn
      exact ((hbound x hx hreg).2 hB').not_ge hxB
    rw [← hy', C.proj_liftA] at hxy
    obtain rfl := Subtype.ext hxy
    have := hρ x hx
    rw [← hy'] at this
    exact absurd hy this.not_gt
  -- bounded times give a piece through the point
  rw [tendsto_atTop] at htop
  rw [tendsto_atBot] at hbot
  push Not at htop hbot
  obtain ⟨b, hb⟩ := htop
  obtain ⟨a, ha'⟩ := hbot
  obtain ⟨τ, -, hτ⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map ts)
    (le_principal_iff.2 ((ha'.and hb).mono fun x h => ⟨h.1.le, h.2.le⟩ :
      ∀ᶠ x in (l : Filter M), ts x ∈ Icc a b))
  obtain ⟨y₀, hy₀, hy₀l⟩ :=
    exists_curveReaches_of_tendsto hgl.1 (hr.mono fun x h => h.2) hq hτ
  rw [tendsto_nhds_unique hy₀l hid] at hy₀
  have hqi : q ∈ (𝓡∂ 3).interior M := (mem_interior_iff_of_reaches hy₀ (by simp [hq0])
    (hgl.abs_lt_one_of_interior (fun p => hgl.abs_lt_one_of_zero) hx₀.1)).2 hx₀.1
  obtain ⟨p₀, rfl⟩ := D.range_inclusion.superset ⟨hqi, hq0⟩
  obtain ⟨z, -, hz⟩ := ha.exists_piece hy₀ hx₀
  exact hno z τ hz

/-- **The function on the pieces.** -/
theorem exists_pieceFunction :
    ∃ R : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ R ((𝓡∂ 3).interior M \ S.carrier) ∧
      (∀ x ∈ (𝓡∂ 3).interior M \ S.carrier, R x ∈ Ioc (0 : ℝ) 1) ∧
      (∀ z t x, D.IsOnPiece C S z t x → ρ z ≤ 1 / 2 → R x = ρ z) ∧
      (∀ z t x, D.IsOnPiece C S z t x → 1 / 2 < ρ z → 1 / 2 < R x) ∧
      (∀ x ∈ (𝓡∂ 3).interior M \ S.carrier, (∀ z t, ¬ D.IsOnPiece C S z t x) → R x = 1) ∧
      ∀ (c : ℝ → M) (r r' : ℝ), r ≤ r' → IsMIntegralCurveOn c D.field (Icc r r') →
        (∀ s ∈ Icc r r', c s ∈ (𝓡∂ 3).interior M \ S.carrier) → R (c r) = R (c r') := by
  classical
  set σ : ℝ → ℝ := fun r => r + (1 - r) * Real.smoothTransition (2 * r - 1) with hσ
  have hσs : ContDiff ℝ ∞ σ := contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hσ1 : ∀ r, 1 ≤ r → σ r = 1 := fun r hr => by
    simp only [hσ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * r - 1)]
    ring
  have hσ0 : ∀ r, r ≤ 1 / 2 → σ r = r := fun r hr => by
    simp only [hσ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * r - 1 ≤ 0)]
    ring
  have hσb : ∀ r, r ≤ 1 → r ≤ σ r ∧ σ r ≤ 1 := fun r hr => by
    have h0 := Real.smoothTransition.nonneg (2 * r - 1)
    have h1 := Real.smoothTransition.le_one (2 * r - 1)
    simp only [hσ]
    constructor <;> nlinarith
  set R : M → ℝ := fun x =>
    if h : ∃ z t, D.IsOnPiece C S z t x then σ (ρ h.choose) else 1 with hR
  have hRp : ∀ z t x, D.IsOnPiece C S z t x → R x = σ (ρ z) := fun z t x h => by
    have hex : ∃ z t, D.IsOnPiece C S z t x := ⟨z, t, h⟩
    simp only [hR, dif_pos hex]
    rw [(ha.piece_unique hex.choose_spec.choose_spec h).1]
  have hRn : ∀ x, (∀ z t, ¬ D.IsOnPiece C S z t x) → R x = 1 := fun x h =>
    dif_neg fun ⟨z, t, hz⟩ => h z t hz
  refine ⟨R, fun x hx => ContMDiffAt.contMDiffWithinAt ?_, fun x hx => ?_,
    fun z t x h hz => by rw [hRp z t x h, hσ0 _ hz], fun z t x h hz => ?_, fun x _ => hRn x,
    fun c r r' hrr' hc hU => ?_⟩
  · by_cases h : ∃ z t, D.IsOnPiece C S z t x
    · obtain ⟨z, t, h⟩ := h
      obtain ⟨π, τ, hπ, -, -, -, hev⟩ := ha.exists_local_piece h
      exact ((hσs.contMDiff.comp hE.contMDiff).contMDiffAt.comp x hπ).congr_of_eventuallyEq
        (hev.mono fun y hy => hRp _ _ y hy)
    · push Not at h
      refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hE.eventually_two_lt ha hx h] with y hy
      by_cases h' : ∃ z t, D.IsOnPiece C S z t y
      · obtain ⟨z, t, h'⟩ := h'
        rw [hRp z t y h', hσ1 _ (by linarith [hy z t h'])]
      · push Not at h'
        exact hRn y h'
  · by_cases h : ∃ z t, D.IsOnPiece C S z t x
    · obtain ⟨z, t, h⟩ := h
      rw [hRp z t x h]
      rcases le_total (ρ z) 1 with hz | hz
      · exact ⟨(hE.pos z).trans_le (hσb _ hz).1, (hσb _ hz).2⟩
      · rw [hσ1 _ hz]
        exact ⟨one_pos, le_rfl⟩
    · push Not at h
      rw [hRn x h]
      exact ⟨one_pos, le_rfl⟩
  · rw [hRp z t x h]
    rcases le_total (ρ z) 1 with hz1 | hz1
    · exact hz.trans_le (hσb _ hz1).1
    · rw [hσ1 _ hz1]; norm_num
  · by_cases h : ∃ z t, D.IsOnPiece C S z t (c r)
    · obtain ⟨z, t, h⟩ := h
      rw [hRp z t _ h, hRp z _ _
        (h.of_curve ordConnected_Icc hc hU (left_mem_Icc.2 hrr') (right_mem_Icc.2 hrr'))]
    · push Not at h
      rw [hRn _ h, hRn _ fun z t h' => h z _
        (h'.of_curve ordConnected_Icc hc hU (right_mem_Icc.2 hrr') (left_mem_Icc.2 hrr'))]

end IsEndFunction

end BalancedDiagram

end Sutured
