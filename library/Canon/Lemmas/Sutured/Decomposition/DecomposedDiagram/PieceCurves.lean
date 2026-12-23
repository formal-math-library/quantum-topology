/-
Curves along the pieces in the complement of an adapted surface.
-/
import Canon.Lemmas.Manifold.CurveExit
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.PieceFunction

/-!
# Curves along the pieces

Two points of one piece are joined along it.  A point off the surface is followed along the field
until it reaches the surface or the extreme level, or for ever to a zero.  The point of a piece at
a given time depends smoothly on the piece and the time.

## Main results

* `Sutured.BalancedDiagram.IsOnPiece.exists_curve`
* `Sutured.BalancedDiagram.exists_forward`, `Sutured.BalancedDiagram.exists_backward`
* `Sutured.BalancedDiagram.IsAdaptedTo.exists_piece_section`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

/-- An interior point is not at an extreme height. -/
theorem abs_height_lt_one_of_interior (D : BalancedDiagram γ) {y : M}
    (hy : y ∈ (𝓡∂ 3).interior M) : |D.height y| < 1 :=
  D.isGradientLike.abs_lt_one_of_interior (fun _ => D.isGradientLike.abs_lt_one_of_zero) hy

/-- On a curve the height lies between those of the ends. -/
theorem abs_height_le_max {c : ℝ → M} {t : ℝ} (hc : IsMIntegralCurveOn c D.field (uIcc 0 t))
    {r : ℝ} (hr : r ∈ uIcc 0 t) :
    |D.height (c r)| ≤ max |D.height (c 0)| |D.height (c t)| := by
  have hm := D.isGradientLike.monotoneOn_height D.tori_eq_empty ordConnected_uIcc hc
  rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact abs_le_max_abs_abs (hm left_mem_uIcc hr h1) (hm hr right_mem_uIcc h2)
  · rw [max_comm]
    exact abs_le_max_abs_abs (hm right_mem_uIcc hr h1) (hm hr left_mem_uIcc h2)

/-- **Two points of a piece are joined along it.** -/
theorem IsOnPiece.exists_curve {z : C.Decomposed} {t t' : ℝ} {x x' : M}
    (h : D.IsOnPiece C S z t x) (h' : D.IsOnPiece C S z t' x') :
    ∃ c : ℝ → M, IsMIntegralCurveOn c D.field (uIcc t t') ∧ c t = x ∧ c t' = x' ∧
      ∀ s ∈ uIcc t t', D.IsOnPiece C S z s (c s) := by
  have hw := D.isGradientLike.1
  obtain ⟨c₀, hc₀, h0, h1⟩ := h.1.symm.trans hw h'.1
  have hsh : ∀ s, s ∈ uIcc t t' ↔ s - t ∈ uIcc 0 (-t + t') := fun s => by
    simp only [mem_uIcc]
    constructor <;> rintro (⟨a, b⟩ | ⟨a, b⟩)
    all_goals first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr ⟨by linarith, by linarith⟩
  have hc : IsMIntegralCurveOn (fun s => c₀ (s + -t)) D.field (uIcc t t') :=
    (hc₀.comp_add (-t)).mono fun s hs => by
      show s + -t ∈ uIcc 0 (-t + t')
      rw [← sub_eq_add_neg]
      exact (hsh s).1 hs
  have hU : ∀ s ∈ uIcc t t', c₀ (s + -t) ∈ (𝓡∂ 3).interior M \ S.carrier := fun s hs => by
    have hr : s + -t ∈ uIcc 0 (-t + t') := by rw [← sub_eq_add_neg]; exact (hsh s).1 hs
    have hreach : CurveReaches D.field x (s + -t) (c₀ (s + -t)) := by
      have := CurveReaches.of_curve hc₀ ordConnected_uIcc left_mem_uIcc hr
      rwa [h0, sub_zero] at this
    refine ⟨(mem_interior_iff_of_reaches hreach (D.abs_height_lt_one_of_interior h.2.1.1)
      ((abs_height_le_max hc₀ hr).trans_lt ?_)).1 h.2.1.1, fun hS => ?_⟩
    · rw [h0, h1]
      exact max_lt (D.abs_height_lt_one_of_interior h.2.1.1)
        (D.abs_height_lt_one_of_interior h'.2.1.1)
    have hT : CurveReaches D.field (D.inclusion (C.proj z)) s (c₀ (s + -t)) := by
      have := h.1.trans hw hreach
      rwa [show t + (s + -t) = s by ring] at this
    obtain ⟨hA, hB⟩ := h.2.2 s _ hS hT
    obtain ⟨hA', hB'⟩ := h'.2.2 s _ hS hT
    rcases C.exists_lift z with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rcases mem_uIcc.1 hs with ⟨-, h2⟩ | ⟨-, h2⟩
      · linarith [hA' (mem_range_self a)]
      · linarith [hA (mem_range_self a)]
    · rcases mem_uIcc.1 hs with ⟨h2, -⟩ | ⟨h2, -⟩
      · linarith [hB (mem_range_self a)]
      · linarith [hB' (mem_range_self a)]
  refine ⟨fun s => c₀ (s + -t), hc, by simpa using h0, ?_, fun s hs => ?_⟩
  · rw [← h1, add_comm]
  · have hx : D.IsOnPiece C S z t (c₀ (t + -t)) := by rwa [add_neg_cancel, h0]
    have := IsOnPiece.of_curve ordConnected_uIcc hc hU left_mem_uIcc hs hx
    rwa [add_sub_cancel] at this

/-- Through an interior point there are short curves in both directions. -/
theorem exists_step (D : BalancedDiagram γ) {y : M} (hy : y ∈ (𝓡∂ 3).interior M) :
    ∃ ε > 0, (∃ z, CurveReaches D.field y ε z) ∧ ∃ z, CurveReaches D.field y (-ε) z := by
  have hgl := D.isGradientLike
  obtain ⟨s, hs0, hs1⟩ := exists_between (D.abs_height_lt_one_of_interior hy)
  obtain ⟨v, Θ, hΘ, hvw, -⟩ := hgl.exists_heightFlow D.tori_eq_empty
    ((abs_nonneg _).trans hs0.le) hs1 fun q => hgl.abs_lt_one_of_zero
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), |D.height (Θ r y)| < s := by
    refine ((hgl.2.1.continuous.comp (hΘ.continuous_orbit y)).abs.tendsto 0).eventually
      (eventually_lt_nhds ?_)
    rw [Function.comp_apply, hΘ.map_zero]
    exact hs0
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  have hcurve : IsMIntegralCurveOn (fun r => Θ r y) D.field (Ioo (-η) η) := fun r hr => by
    rw [← hvw _ (hball (by rw [dist_zero_right, Real.norm_eq_abs]; exact abs_lt.2 hr)).le]
    exact (hΘ.isMIntegralCurve y r).hasMFDerivWithinAt
  refine ⟨η / 2, half_pos hη, ⟨Θ (η / 2) y, ?_⟩, Θ (-(η / 2)) y, ?_⟩
  all_goals refine ⟨fun r => Θ r y, hcurve.mono fun r hr => ?_, hΘ.map_zero y, rfl⟩
  · rw [uIcc_of_le (half_pos hη).le] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · rw [uIcc_of_ge (neg_nonpos.2 (half_pos hη).le)] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- The complement of a surface in the interior is open. -/
theorem _root_.Sutured.DecomposingSurface.isOpen_interior_diff_carrier
    (S : DecomposingSurface γ) : IsOpen ((𝓡∂ 3).interior M \ S.carrier) :=
  ((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp)).sdiff S.isClosed_carrier

/-- **Forwards** a point off the surface runs to a zero without meeting it, or reaches it or the
level one. -/
theorem exists_forward (D : BalancedDiagram γ) (S : DecomposingSurface γ) {x : M}
    (hx : x ∈ (𝓡∂ 3).interior M \ S.carrier) :
    (∃ (c : ℝ → M) (p : M), IsMIntegralCurveOn c D.field (Ici 0) ∧ c 0 = x ∧
        (∀ r, 0 ≤ r → c r ∈ (𝓡∂ 3).interior M \ S.carrier) ∧ D.field p = 0 ∧
        Tendsto c atTop (𝓝 p)) ∨
      ∃ (c : ℝ → M) (τ : ℝ), 0 < τ ∧ IsMIntegralCurveOn c D.field (Icc 0 τ) ∧ c 0 = x ∧
        (∀ r ∈ Ico 0 τ, c r ∈ (𝓡∂ 3).interior M \ S.carrier) ∧
        (c τ ∈ S.carrier ∨ D.height (c τ) = 1) := by
  have hgl := D.isGradientLike
  obtain ⟨c, hc, hc0, hcU⟩ | ⟨c, τ, hτ, hc, hc0, hcU, hout⟩ :=
    exists_endless_or_exit hgl.1 S.isOpen_interior_diff_carrier
      (fun y hy => (D.exists_step hy.1).imp fun ε hε => ⟨hε.1, hε.2.1⟩) hx
  · refine Or.inl ?_
    by_cases h0 : D.field x = 0
    · refine ⟨c, x, hc, hc0, hcU, h0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop 0] with r hr
      rw [apply_eq_of_field_eq_zero hgl.1 ordConnected_Ici hc self_mem_Ici hr (hc0 ▸ h0), hc0]
    · obtain ⟨p, hp, -, hlim⟩ := hgl.exists_tendsto_atTop D.tori_eq_empty hc (hc0 ▸ h0)
      exact ⟨c, p, hc, hc0, hcU, hp, hlim⟩
  · refine Or.inr ⟨c, τ, hτ, hc, hc0, hcU, or_iff_not_imp_left.2 fun hS => ?_⟩
    have hb := hgl.2.2.2.2.2.2.1.1 (c τ)
    by_contra hne
    have hle : D.height x ≤ D.height (c τ) := hc0 ▸
      hgl.monotoneOn_height D.tori_eq_empty ordConnected_Icc hc (left_mem_Icc.2 hτ.le)
        (right_mem_Icc.2 hτ.le) hτ.le
    have hlt : |D.height (c τ)| < 1 := abs_lt.2
      ⟨(abs_lt.1 (D.abs_height_lt_one_of_interior hx.1)).1.trans_le hle, lt_of_le_of_ne hb.2 hne⟩
    exact hout ⟨(hgl.mem_interior_iff_of_abs_lt D.tori_eq_empty hτ.le hc
      (hc0 ▸ D.abs_height_lt_one_of_interior hx.1) hlt).1 (hc0 ▸ hx.1), hS⟩

/-- **Backwards** a point off the surface comes from a zero without meeting it, or from it or
from the level minus one. -/
theorem exists_backward (D : BalancedDiagram γ) (S : DecomposingSurface γ) {x : M}
    (hx : x ∈ (𝓡∂ 3).interior M \ S.carrier) :
    (∃ (c : ℝ → M) (p : M), IsMIntegralCurveOn c D.field (Iic 0) ∧ c 0 = x ∧
        (∀ r, r ≤ 0 → c r ∈ (𝓡∂ 3).interior M \ S.carrier) ∧ D.field p = 0 ∧
        Tendsto c atBot (𝓝 p)) ∨
      ∃ (c : ℝ → M) (τ : ℝ), τ < 0 ∧ IsMIntegralCurveOn c D.field (Icc τ 0) ∧ c 0 = x ∧
        (∀ r ∈ Ioc τ 0, c r ∈ (𝓡∂ 3).interior M \ S.carrier) ∧
        (c τ ∈ S.carrier ∨ D.height (c τ) = -1) := by
  have hgl := D.isGradientLike
  have hneg : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      fun q => (⟨q, -D.field q⟩ : TangentBundle (𝓡∂ 3) M) := by
    simpa using hgl.1.const_smul_section (a := (-1 : ℝ))
  have hrev : ∀ {c : ℝ → M} {s : Set ℝ}, IsMIntegralCurveOn c (fun q => -D.field q) s →
      IsMIntegralCurveOn (c ∘ fun r => r * (-1)) D.field {r | r * (-1) ∈ s} := fun {c s} hc => by
    simpa [Pi.smul_def, Pi.neg_def] using hc.comp_mul (-1)
  obtain ⟨c, hc, hc0, hcU⟩ | ⟨c, τ, hτ, hc, hc0, hcU, hout⟩ :=
    exists_endless_or_exit hneg S.isOpen_interior_diff_carrier (fun y hy =>
      (D.exists_step hy.1).imp fun ε hε => ⟨hε.1, hε.2.2.imp fun z hz => by simpa using hz.neg⟩)
      hx
  · have hc' : IsMIntegralCurveOn (c ∘ fun r => r * (-1)) D.field (Iic 0) :=
      (hrev hc).mono fun r (hr : r ≤ 0) => show 0 ≤ r * (-1) by linarith
    have h00 : (c ∘ fun r => r * (-1)) 0 = x := by simp [hc0]
    refine Or.inl ?_
    by_cases h0 : D.field x = 0
    · refine ⟨_, x, hc', h00, fun r hr => hcU _ (by linarith), h0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_le_atBot 0] with r hr
      rw [apply_eq_of_field_eq_zero hgl.1 ordConnected_Iic hc' self_mem_Iic hr
        (h00.symm ▸ h0), h00]
    · obtain ⟨p, hp, -, hlim⟩ := hgl.exists_tendsto_atBot D.tori_eq_empty hc' (h00.symm ▸ h0)
      exact ⟨_, p, hc', h00, fun r hr => hcU _ (by linarith), hp, hlim⟩
  · have hc' : IsMIntegralCurveOn (c ∘ fun r => r * (-1)) D.field (Icc (-τ) 0) :=
      (hrev hc).mono fun r hr => show r * (-1) ∈ Icc 0 τ from
        ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h00 : (c ∘ fun r => r * (-1)) 0 = x := by simp [hc0]
    have hτc : (c ∘ fun r => r * (-1)) (-τ) = c τ := by simp
    refine Or.inr ⟨_, -τ, by linarith, hc', h00,
      fun r hr => hcU _ ⟨by linarith [hr.2], by linarith [hr.1]⟩,
      or_iff_not_imp_left.2 fun hS => ?_⟩
    rw [hτc] at hS ⊢
    by_contra hne
    have hle : D.height (c τ) ≤ D.height x := by
      have := hgl.monotoneOn_height D.tori_eq_empty ordConnected_Icc hc'
        (left_mem_Icc.2 (neg_nonpos.2 hτ.le)) (right_mem_Icc.2 (neg_nonpos.2 hτ.le))
        (neg_nonpos.2 hτ.le)
      simpa [hc0] using this
    have hlt : |D.height (c τ)| < 1 := abs_lt.2
      ⟨lt_of_le_of_ne (hgl.2.2.2.2.2.2.1.1 (c τ)).1 (Ne.symm hne),
        hle.trans_lt (abs_lt.1 (D.abs_height_lt_one_of_interior hx.1)).2⟩
    refine hout ⟨?_, hS⟩
    have h := hgl.mem_interior_iff_of_abs_lt D.tori_eq_empty (neg_nonpos.2 hτ.le) hc'
      (by rwa [hτc]) (by rw [h00]; exact D.abs_height_lt_one_of_interior hx.1)
    rw [hτc, h00] at h
    exact h.2 hx.1

namespace IsAdaptedTo

variable (ha : D.IsAdaptedTo C S)

include ha

/-- **The point of a piece at a time depends smoothly on both.** -/
theorem exists_piece_section {z₀ : C.Decomposed} {t₀ : ℝ} {x₀ : M}
    (h₀ : D.IsOnPiece C S z₀ t₀ x₀) :
    ∃ ζ : C.Decomposed × ℝ → M,
      ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ ζ (z₀, t₀) ∧ ζ (z₀, t₀) = x₀ ∧
      ∀ᶠ a in 𝓝 (z₀, t₀), D.IsOnPiece C S a.1 a.2 (ζ a) := by
  have hgl := D.isGradientLike
  obtain ⟨s, hs0, hs1⟩ := exists_between (D.abs_height_lt_one_of_interior h₀.2.1.1)
  obtain ⟨v, Θ, hΘ, hvw, -⟩ := hgl.exists_heightFlow D.tori_eq_empty
    ((abs_nonneg _).trans hs0.le) hs1 fun q => hgl.abs_lt_one_of_zero
  have hflow : ∀ q t, D.height q = 0 → |D.height (Θ t q)| ≤ s →
      CurveReaches D.field q t (Θ t q) := fun q t hq ht => by
    refine ⟨fun u => Θ u q, fun u hu => ?_, hΘ.map_zero q, rfl⟩
    have hm := hΘ.monotone_height q
    have h0 : D.height (Θ 0 q) = 0 := by rw [hΘ.map_zero, hq]
    have hb : |D.height (Θ u q)| ≤ s := by
      rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le.2 ⟨by linarith [hm h1, (abs_le.1 ht).1, (abs_nonneg _).trans ht],
          by linarith [hm h2, (abs_le.1 ht).2]⟩
      · exact abs_le.2 ⟨by linarith [hm h1, (abs_le.1 ht).1],
          by linarith [hm h2, (abs_le.1 ht).2, (abs_nonneg _).trans ht]⟩
    rw [← hvw _ hb]
    exact (hΘ.isMIntegralCurve q u).hasMFDerivWithinAt
  set ζ : C.Decomposed × ℝ → M := fun a => Θ a.2 (D.inclusion (C.proj a.1))
  have hproj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ C.proj := fun z =>
    ⟨(C.contMDiff_proj z).1, ((C.contMDiff_proj z).2.restrict_scalars ℝ).of_le le_top⟩
  have hζs : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ ζ (z₀, t₀) :=
    ContMDiffAt.comp (g := fun p : ℝ × M => Θ p.1 p.2)
      (f := fun a : C.Decomposed × ℝ => (a.2, D.inclusion (C.proj a.1))) (z₀, t₀)
      (hΘ.contMDiffAt_flow (D.inclusion_mem_level _).1)
      (contMDiffAt_snd.prodMk ((D.contMDiff.comp hproj).contMDiffAt.comp _ contMDiffAt_fst))
  have hζ₀ : ζ (z₀, t₀) = x₀ := by
    obtain ⟨c, hc, hc0, hct⟩ := h₀.1
    have hs' : ∀ u ∈ uIcc 0 t₀, |D.height (c u)| ≤ s := fun u hu =>
      (abs_height_le_max hc hu).trans <| max_le
        (by rw [hc0, (D.inclusion_mem_level _).2, abs_zero]; exact (abs_nonneg _).trans hs0.le)
        (hct ▸ hs0.le)
    refine CurveReaches.eq hΘ.contMDiff_field (q := D.inclusion (C.proj z₀)) (t := t₀)
      ⟨fun u => Θ u _, (hΘ.isMIntegralCurve _).isMIntegralCurveOn _, hΘ.map_zero _, rfl⟩
      ⟨c, fun u hu => ?_, hc0, hct⟩
    rw [hvw _ (hs' u hu)]
    exact hc u hu
  obtain ⟨π, τ, hπ, -, hπ₀, -, hπev⟩ := ha.exists_local_piece h₀
  have hζt : Tendsto ζ (𝓝 (z₀, t₀)) (𝓝 x₀) := hζ₀ ▸ hζs.continuousAt.tendsto
  obtain ⟨W, hW, hWinj⟩ : ∃ W ∈ 𝓝 z₀, InjOn C.proj W := by
    obtain ⟨e, he, hee⟩ := C.isLocalHomeomorph_proj z₀
    exact ⟨e.source, e.open_source.mem_nhds he, hee ▸ e.injOn⟩
  refine ⟨ζ, hζs, hζ₀, ?_⟩
  filter_upwards [hζt.eventually hπev,
    hζt.eventually (((hgl.2.1.continuous.abs).tendsto x₀).eventually (eventually_lt_nhds hs0)),
    hζt.eventually (S.isOpen_interior_diff_carrier.mem_nhds h₀.2.1),
    (continuousAt_fst (p := (z₀, t₀))).preimage_mem_nhds hW,
    (((hπ₀ ▸ hπ.continuousAt.tendsto : Tendsto π (𝓝 x₀) (𝓝 z₀))).comp hζt).eventually hW]
    with a hπa hsa hUa hWa hWπ
  obtain ⟨z', hz', hpiece⟩ := ha.exists_piece
    (hflow _ a.2 (D.inclusion_mem_level (C.proj a.1)).2 hsa.le) hUa
  obtain ⟨he, -⟩ := ha.piece_unique hπa hpiece
  have he' : z' = a.1 := hWinj (he ▸ hWπ) hWa hz'
  rwa [he'] at hpiece

end IsAdaptedTo

end Sutured.BalancedDiagram
