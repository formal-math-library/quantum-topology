/-
The star of a cusp is a product.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CuspFlow
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The star of a cusp

A linear function that vanishes at the cusp and is positive on the cone gives every point of the
cone a direction from the cusp, in the plane where this function and the time vanish.  Points of
the star with one direction differ by the flow, so the direction and the weight of the bare cusp
are coordinates of the star: an open set of the plane times the open unit interval.

## Main definitions

* `LowDimensionalTopology.Tower.starDirection`, `LowDimensionalTopology.Tower.cuspStar`.

## Main results

* `LowDimensionalTopology.Tower.IsDeveloped.exists_starHomeomorph`: the chart, with the flow as vertical
  lines.
-/

open Set Filter Pointwise
open scoped Classical Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The direction of `x` seen from the cusp `n`, measured from that of `o`. -/
def starDirection (ℓ : V →L[ℝ] ℝ) (o n : V) (x : V) : V :=
  (ℓ x)⁻¹ • x - (ℓ o)⁻¹ • o - ((ℓ x)⁻¹ - (ℓ o)⁻¹) • n

/-- The star of a cusp label. -/
def cuspStar (B : G → V →L[ℝ] ℝ) (τ : V →L[ℝ] ℝ) (future C : Set V) (q : Set G → V) (A : Set G) :
    Set V :=
  {x | (x ∈ C ∧ x ∈ future) ∧ 0 < starWeight B τ C q A x}

variable {ρ : G →* (V ≃L[ℝ] V)} {B : G → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ} {future C : Set V}
  {q : Set G → V} {A : Set G} {ℓ : V →L[ℝ] ℝ} {o x y : V}

namespace IsDeveloped

variable (h : IsDeveloped ρ B τ future C q)
include h

/-- The cone is convex. -/
theorem convex_future : Convex ℝ future := by
  intro u hu v hv a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · simp only [zero_add] at hab
    simpa [hab] using hv
  rcases hb.eq_or_lt with rfl | hb
  · simp only [add_zero] at hab
    simpa [hab] using hu
  exact h.labelSpace.add_mem _ (h.labelSpace.smul_mem u hu a ha) _
    (_root_.subset_closure (h.labelSpace.smul_mem v hv b hb))

/-- The cusp point of an infinite label is not in the cone. -/
theorem mark_mem (hA : A ∈ labels B '' C) (hAi : A.Infinite) :
    (τ (q A))⁻¹ • q A ∈ C ∧ (τ (q A))⁻¹ • q A ∉ future := by
  obtain ⟨y, hy, rfl⟩ := hA
  obtain ⟨hm, hl⟩ := h.labelling.mark y hy
  exact ⟨hm, fun hf => hAi (OrderDual.toDual.injective hl ▸ (h.labelSpace.finite_labels hf).1)⟩

/-- The directions lie in the plane where the function and the time vanish. -/
theorem starDirection_mem (hℓ : ℓ (q A) = 0) (hℓf : ∀ v ∈ future, 0 < ℓ v)
    (hA : A ∈ labels B '' C) (ho : o ∈ future) (ho1 : τ o = 1) (hx : x ∈ C) (hxf : x ∈ future) :
    ℓ (starDirection ℓ o ((τ (q A))⁻¹ • q A) x) = 0 ∧
      τ (starDirection ℓ o ((τ (q A))⁻¹ • q A) x) = 0 := by
  have hT := (h.mark_pos A hA).ne'
  constructor <;>
    simp [starDirection, hℓ, ho1, h.time_eq x hx, hT, (hℓf x hxf).ne', (hℓf o ho).ne']

omit h in
/-- A point on the line through `x` and the cusp has the direction of `x`. -/
theorem starDirection_eq_of_line {n : V} {a k : ℝ} (hℓn : ℓ n = 0) (hn1 : τ n = 1)
    (hx1 : τ x = 1) (hy1 : τ (a • x + k • n) = 1) (ha : a ≠ 0) :
    starDirection ℓ o n (a • x + k • n) = starDirection ℓ o n x := by
  have hk : k = 1 - a := by
    simp [hx1, hn1] at hy1
    linarith
  subst hk
  rcases eq_or_ne (ℓ x) 0 with h0 | h0
  · simp [starDirection, hℓn, h0]
  have h1 : ℓ (a • x + (1 - a) • n) = a * ℓ x := by simp [hℓn]
  rw [starDirection, starDirection, h1, smul_add, smul_smul, smul_smul,
    show (a * ℓ x)⁻¹ * a = (ℓ x)⁻¹ by field_simp]
  have h2 : (a * ℓ x)⁻¹ * (1 - a) = (a * ℓ x)⁻¹ - (ℓ x)⁻¹ := by field_simp
  rw [h2]
  module

/-- **The flow keeps the direction.** -/
theorem starDirection_flowPoint (hℓ : ℓ (q A) = 0) (hA : A ∈ labels B '' C)
    (hAi : A.Infinite) (hx : x ∈ cuspStar B τ future C q A) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    starDirection ℓ o ((τ (q A))⁻¹ • q A) (flowPoint B τ C q A β x) =
      starDirection ℓ o ((τ (q A))⁻¹ • q A) x := by
  obtain ⟨⟨hxC, hxf⟩, hb⟩ := hx
  have hT := (h.mark_pos A hA).ne'
  have hTx := (h.exists_chainWeight (h.markWeight_spec hxC).1).1
  have hne := h.flowPoint_time_ne hAi hxC hxf hb hβ
  obtain ⟨hy, -, -⟩ := h.flowPoint_spec hAi hxC hxf hb hβ
  set T := τ (markSum q (markWeight B τ C q x))
  set c := flowShift B τ C q A β x
  set D := τ (T • x + c • q A)
  have heq : flowPoint B τ C q A β x =
      (D⁻¹ * T) • x + (D⁻¹ * c * τ (q A)) • (τ (q A))⁻¹ • q A := by
    rw [flowPoint, rayPoint, smul_add, smul_smul, smul_smul, smul_smul, mul_assoc _ _ (τ (q A))⁻¹,
      mul_inv_cancel₀ hT, mul_one]
  rw [heq] at hy ⊢
  exact starDirection_eq_of_line (by simp [hℓ]) (by simp [hT]) (h.time_eq x hxC)
    (h.time_eq _ hy) (mul_ne_zero (inv_ne_zero hne) hTx.ne')

/-- Points of one direction are on one line of the flow. -/
theorem flowPoint_eq_of_starDirection (hℓf : ∀ v ∈ future, 0 < ℓ v)
    (hA : A ∈ labels B '' C) (hAi : A.Infinite) (hx : x ∈ cuspStar B τ future C q A)
    (hy : y ∈ cuspStar B τ future C q A)
    (he : starDirection ℓ o ((τ (q A))⁻¹ • q A) x = starDirection ℓ o ((τ (q A))⁻¹ • q A) y) :
    flowPoint B τ C q A (starWeight B τ C q A y) x = y := by
  have hT := h.mark_pos A hA
  have hlt : ∀ {z}, z ∈ cuspStar B τ future C q A → starWeight B τ C q A z ∈ Ioo (0 : ℝ) 1 := by
    intro z hz
    refine ⟨hz.2, ?_⟩
    rw [starWeight_eq]
    refine max_lt one_pos ?_
    linarith [h.weight_lt_one hz.1.1 hz.1.2 hAi,
      outerBound_nonneg (S := (markWeight B τ C q z).support) (w := markWeight B τ C q z)
        (c := {A})]
  -- one of the two is the other moved towards the cusp
  suffices key : ∀ {x y}, x ∈ cuspStar B τ future C q A → y ∈ cuspStar B τ future C q A →
      ∀ a k : ℝ, 0 < a → 0 ≤ k → y = a • x + k • (τ (q A))⁻¹ • q A →
      flowPoint B τ C q A (starWeight B τ C q A y) x = y by
    have hlx := hℓf x hx.1.2
    have hly := hℓf y hy.1.2
    set n := (τ (q A))⁻¹ • q A
    have hline : y = (ℓ y / ℓ x) • x + (1 - ℓ y / ℓ x) • n := by
      have h1 : (ℓ y)⁻¹ • y - (ℓ y)⁻¹ • n = (ℓ x)⁻¹ • x - (ℓ x)⁻¹ • n := by
        simp only [starDirection, sub_smul] at he
        linear_combination (norm := module) -he
      have h2 := congrArg (fun v => ℓ y • v) h1
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hly.ne', one_smul, ← div_eq_mul_inv] at h2
      linear_combination (norm := module) h2
    rcases le_total (ℓ y / ℓ x) 1 with hle | hle
    · exact key hx hy _ _ (div_pos hly hlx) (by linarith) hline
    · have hline' : x = (ℓ x / ℓ y) • y + (1 - ℓ x / ℓ y) • n := by
        have h3 := congrArg (fun v => (ℓ x / ℓ y) • v) hline
        simp only [smul_add, smul_smul] at h3
        rw [show ℓ x / ℓ y * (ℓ y / ℓ x) = 1 by field_simp, one_smul,
          show ℓ x / ℓ y * (1 - ℓ y / ℓ x) = ℓ x / ℓ y - 1 by field_simp] at h3
        linear_combination (norm := module) -h3
      have hback := key hy hx _ _ (div_pos hlx hly)
        (by rw [sub_nonneg, div_le_one hly]; exact (one_le_div hlx).1 hle) hline'
      calc flowPoint B τ C q A (starWeight B τ C q A y) x
          = flowPoint B τ C q A (starWeight B τ C q A y)
              (flowPoint B τ C q A (starWeight B τ C q A x) y) := by rw [hback]
        _ = flowPoint B τ C q A (starWeight B τ C q A y) y :=
            h.flowPoint_flowPoint hAi hy.1.1 hy.1.2 hy.2 (hlt hx) (hlt hy)
        _ = y := h.flowPoint_starWeight hy.1.1 hy.2
  intro x y hx hy a k ha hk hyeq
  obtain ⟨hw, -⟩ := h.markWeight_spec hx.1.1
  have hTx := (h.exists_chainWeight hw).1
  set T := τ (markSum q (markWeight B τ C q x)) with hTdef
  set c := k * T / (a * τ (q A)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hAs := mem_support_of_starWeight_pos hx.2
  obtain ⟨hmem, hsub, hval⟩ :=
    h.rayPoint_spec hx.1.1 (c := c) hAs (add_nonneg (hw.nonneg A) hc0) (by linarith)
  have hpt : rayPoint B τ C q A c x = y := by
    have hak : a + k = 1 := by
      have := h.time_eq y hy.1.1
      rw [hyeq] at this
      simpa [h.time_eq x hx.1.1, hT.ne'] using this
    have hcomb : T • x + c • q A = (T / a) • y := by
      rw [hyeq, smul_add, smul_smul, smul_smul, smul_smul, hc,
        show T / a * a = T by field_simp,
        show T / a * k * (τ (q A))⁻¹ = k * T / (a * τ (q A)) by field_simp]
    rw [rayPoint, ← hTdef, hcomb, map_smul, smul_eq_mul, h.time_eq y hy.1.1, mul_one, smul_smul,
      inv_mul_cancel₀ (div_pos hTx ha).ne', one_smul]
  have hb : starWeight B τ C q A y = (markWeight B τ C q x A + c -
      outerBound (markWeight B τ C q x).support (markWeight B τ C q x) {A}) / (1 + c) := by
    have := hy.2
    rw [← hpt, starWeight_eq, starWeight_of_weights (by linarith) hsub hval, hval, if_pos rfl,
      ← sub_div] at this ⊢
    exact max_eq_right (not_le.1 fun hle => this.ne' (max_eq_left hle)).le
  have hshift : flowShift B τ C q A (starWeight B τ C q A y) x = c := by
    have h1 : (1 : ℝ) + c ≠ 0 := by linarith
    have h2 := hlt hy
    rw [flowShift, div_eq_iff (by linarith [h2.2]), hb]
    field_simp
    ring
  rw [flowPoint, hshift, hpt]

/-- **The chart of the star**: the direction and the weight of the bare cusp. -/
theorem exists_starHomeomorph (hℓ : ℓ (q A) = 0) (hℓf : ∀ v ∈ future, 0 < ℓ v)
    (hA : A ∈ labels B '' C) (hAi : A.Infinite) (ho : o ∈ future) (ho1 : τ o = 1) :
    ∃ (U : Set ↥(LinearMap.ker ℓ.toLinearMap ⊓ LinearMap.ker τ.toLinearMap))
      (e : cuspStar B τ future C q A ≃ₜ U × Ioo (0 : ℝ) 1),
      IsOpen U ∧ ∀ x, ((e x).1.1 : V) = starDirection ℓ o ((τ (q A))⁻¹ • q A) x.1 ∧
        (e x).2.1 = starWeight B τ C q A x.1 ∧
        ∀ β : Ioo (0 : ℝ) 1, (e.symm ((e x).1, β)).1 = flowPoint B τ C q A β.1 x.1 := by
  set D := cuspStar B τ future C q A
  set n := (τ (q A))⁻¹ • q A
  set W := LinearMap.ker ℓ.toLinearMap ⊓ LinearMap.ker τ.toLinearMap
  let σ : D → W := fun x => ⟨starDirection ℓ o n x.1,
    Submodule.mem_inf.2 (h.starDirection_mem hℓ hℓf hA ho ho1 x.2.1.1 x.2.1.2)⟩
  have hσc : Continuous σ := by
    refine Continuous.subtype_mk ?_ _
    have hinv : Continuous fun x : D => (ℓ x.1)⁻¹ :=
      (ℓ.continuous.comp continuous_subtype_val).inv₀ fun x => (hℓf _ x.2.1.2).ne'
    exact ((hinv.smul continuous_subtype_val).sub continuous_const).sub
      ((hinv.sub continuous_const).smul continuous_const)
  have hbIoo : ∀ x : D, starWeight B τ C q A x.1 ∈ Ioo (0 : ℝ) 1 := fun x => ⟨x.2.2, by
    rw [starWeight_eq]
    refine max_lt one_pos ?_
    linarith [h.weight_lt_one x.2.1.1 x.2.1.2 hAi,
      outerBound_nonneg (S := (markWeight B τ C q x.1).support) (w := markWeight B τ C q x.1)
        (c := {A})]⟩
  have hflow : ∀ (x : D) (β : Ioo (0 : ℝ) 1), flowPoint B τ C q A β.1 x.1 ∈ D := fun x β => by
    obtain ⟨h1, h2, h3⟩ := h.flowPoint_spec hAi x.2.1.1 x.2.1.2 x.2.2 β.2
    exact ⟨⟨h1, h2⟩, by rw [h3]; exact β.2.1⟩
  -- near a point, the points with a given direction are reached by a shift in the plane
  let shift : D → W → V := fun x u => x.1 + ℓ x.1 • ((u : V) - (σ x : V))
  have hshift : ∀ x : D, ∀ᶠ u in 𝓝 (σ x), ∃ hu : shift x u ∈ D, σ ⟨shift x u, hu⟩ = u := by
    intro x
    have hc : Continuous (shift x) :=
      continuous_const.add ((continuous_subtype_val.sub continuous_const).const_smul (ℓ x.1))
    have htime : ∀ u, τ (shift x u) = 1 := fun u => by
      have h1 : τ (u : V) = 0 := (Submodule.mem_inf.1 u.2).2
      have h2 : τ (σ x : V) = 0 := (Submodule.mem_inf.1 (σ x).2).2
      simp [shift, h.time_eq _ x.2.1.1, h1, h2]
    have hx0 : shift x (σ x) = x.1 := by simp [shift]
    have hfut : ∀ᶠ u in 𝓝 (σ x), shift x u ∈ future :=
      hc.continuousAt.preimage_mem_nhds (h.labelSpace.isOpen.mem_nhds (hx0.symm ▸ x.2.1.2))
    have hwithin : Tendsto (shift x) (𝓝 (σ x)) (𝓝[{v ∈ C | v ∈ future}] x.1) :=
      tendsto_nhdsWithin_iff.2 ⟨hx0 ▸ hc.tendsto (σ x),
        hfut.mono fun u hu => ⟨h.mem_of_future _ hu (htime u), hu⟩⟩
    have hpos : ∀ᶠ u in 𝓝 (σ x), 0 < starWeight B τ C q A (shift x u) :=
      hwithin.eventually ((h.continuousOn_starWeight x.1 x.2.1).eventually (lt_mem_nhds x.2.2))
    filter_upwards [hfut, hpos] with u hu hb
    refine ⟨⟨⟨h.mem_of_future _ hu (htime u), hu⟩, hb⟩, Subtype.ext ?_⟩
    have h1 : ℓ (u : V) = 0 := (Submodule.mem_inf.1 u.2).1
    have h2 : ℓ (σ x : V) = 0 := (Submodule.mem_inf.1 (σ x).2).1
    have hl : ℓ (shift x u) = ℓ x.1 := by simp [shift, h1, h2]
    show starDirection ℓ o n (shift x u) = u
    rw [starDirection, hl]
    simp only [shift]
    rw [smul_add, smul_smul, inv_mul_cancel₀ (hℓf _ x.2.1.2).ne', one_smul]
    simp only [σ, starDirection]
    abel
  set U : Set W := range σ
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun u ⟨x, hx⟩ => hx ▸
    (hshift x).mono fun u ⟨hu, he⟩ => ⟨_, he⟩
  choose pre hpre using fun u : U => u.2
  have hkey : ∀ (x : D) (u : U), σ x = u.1 → ∀ β : Ioo (0 : ℝ) 1,
      flowPoint B τ C q A β.1 (pre u).1 = flowPoint B τ C q A β.1 x.1 := by
    intro x u hxu β
    have hd : starDirection ℓ o n (pre u).1 = starDirection ℓ o n x.1 :=
      congrArg Subtype.val ((hpre u).trans hxu.symm)
    conv_rhs => rw [← h.flowPoint_eq_of_starDirection hℓf hA hAi (pre u).2 x.2 hd]
    exact (h.flowPoint_flowPoint hAi (pre u).2.1.1 (pre u).2.1.2 (pre u).2.2 (hbIoo x) β.2).symm
  let e : D ≃ U × Ioo (0 : ℝ) 1 :=
    { toFun := fun x => (⟨σ x, mem_range_self x⟩, ⟨_, hbIoo x⟩)
      invFun := fun p => ⟨_, hflow (pre p.1) p.2⟩
      left_inv := fun x => Subtype.ext <| by
        show flowPoint B τ C q A (starWeight B τ C q A x.1) (pre _).1 = x.1
        rw [hkey x ⟨σ x, mem_range_self x⟩ rfl ⟨_, hbIoo x⟩,
          h.flowPoint_starWeight x.2.1.1 x.2.2]
      right_inv := fun p => by
        refine Prod.ext (Subtype.ext (Eq.trans (Subtype.ext ?_) (hpre p.1))) (Subtype.ext ?_)
        · exact h.starDirection_flowPoint hℓ hA hAi (pre p.1).2 p.2.2
        · exact (h.flowPoint_spec hAi (pre p.1).2.1.1 (pre p.1).2.1.2 (pre p.1).2.2 p.2.2).2.2 }
  have hto : Continuous e :=
    (hσc.subtype_mk _).prodMk ((h.continuousOn_starWeight.comp_continuous
      continuous_subtype_val fun x => x.2.1).subtype_mk _)
  have hinv : Continuous e.symm := by
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun p => ?_)
    obtain ⟨x, hx⟩ : ∃ x : D, σ x = p.1.1 := p.1.2
    have hev : ∀ᶠ p' in 𝓝 p, ∃ hu : shift x p'.1.1 ∈ D, σ ⟨shift x p'.1.1, hu⟩ = p'.1.1 :=
      (continuous_subtype_val.comp continuous_fst).continuousAt.eventually (hx ▸ hshift x)
    have hc : Continuous fun p' : U × Ioo (0 : ℝ) 1 => (shift x p'.1.1, (p'.2.1 : ℝ)) :=
      (continuous_const.add (((continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst)).sub continuous_const).const_smul
          (ℓ x.1))).prodMk (continuous_subtype_val.comp continuous_snd)
    have hx0 : shift x p.1.1 = x.1 := by simp [shift, hx]
    have hlim : Tendsto (fun p' : U × Ioo (0 : ℝ) 1 => (shift x p'.1.1, (p'.2.1 : ℝ))) (𝓝 p)
        (𝓝[D ×ˢ Ioo (0 : ℝ) 1] (shift x p.1.1, p.2.1)) :=
      tendsto_nhdsWithin_iff.2 ⟨hc.tendsto p, hev.mono fun p' ⟨hu, _⟩ => ⟨hu, p'.2.2⟩⟩
    have hcomp := ((h.continuousOn_flowPoint hAi) (shift x p.1.1, p.2.1)
      ⟨hx0.symm ▸ x.2, p.2.2⟩).tendsto.comp hlim
    have heq : (fun p' => (e.symm p').1) =ᶠ[𝓝 p]
        fun p' => flowPoint B τ C q A p'.2.1 (shift x p'.1.1) :=
      hev.mono fun p' ⟨hu, he⟩ => hkey ⟨_, hu⟩ p'.1 he p'.2
    show Tendsto (fun p' => (e.symm p').1) (𝓝 p) (𝓝 (e.symm p).1)
    rw [show (e.symm p).1 = _ from heq.eq_of_nhds]
    exact hcomp.congr' heq.symm
  refine ⟨U, ⟨e, hto, hinv⟩, hU, fun x => ⟨rfl, rfl, fun β => ?_⟩⟩
  exact hkey x ⟨σ x, mem_range_self x⟩ rfl β

end IsDeveloped

end LowDimensionalTopology.Tower
