/-
Turning all the ends of a link into the body.
-/
import Canon.Lemmas.Skein.RogerYang.Span.Turn
import Canon.Lemmas.Skein.RogerYang.Transfer.Holes

/-!
# Links with all ends turned upwards

In the charts of the holes every link is isotopic to one all of whose ends are straight and point
along the positive imaginary axis, away from the removed discs.

## Main definitions

* `Skein.RogerYang.Holes.IsUp a k e δ`: the end `e` of the `k`-th arc is straight of length `δ` and
  points upwards in the chart of the hole at its puncture.

## Main results

* `Skein.RogerYang.Holes.exists_forall_isUp`: turning all ends upwards.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Holes

open Straighten

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} (H : Holes V) {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
  {a : Fin m → ℝ × ℝ → Sbar × ℝ}

open Classical in
/-- The charts of the holes, as charts at the points of the surface. -/
def chartFun (x : Sbar) : OpenPartialHomeomorph Sbar ℂ :=
  if hx : x ∈ V then H.chart ⟨x, hx⟩
  else (chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph

/-- At a puncture it is the chart of the hole. -/
theorem chartFun_of_mem {x : Sbar} (hx : x ∈ V) : H.chartFun x = H.chart ⟨x, hx⟩ :=
  dif_pos hx

/-- The end `e` of the `k`-th arc leaves its puncture straight upwards in the chart of the hole,
for a time `δ`. -/
def IsUp (a : Fin m → ℝ × ℝ → Sbar × ℝ) (k : Fin m) (e : Bool) (δ : ℝ) : Prop :=
  δ ≤ 1 / 2 ∧ ∃ h w : ℝ,
    IsStraightEnd (H.chartFun (endPoint (a k) e)) (a k ∘ endFlip e) δ Complex.I h w

theorem _root_.Skein.RogerYang.IsLinkParam.endPoint_mem (h : IsLinkParam V c a) (j : Fin m)
    (e : Bool) : endPoint (a j) e ∈ V :=
  ((h.isArcParam j).mem_iff _
    (mapsTo_endFlip e (zero_mk_mem_endRect zero_le_one (by norm_num)))).2
    (by cases e <;> simp [endFlip])

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- One straight end is turned upwards, the others staying straight, or upwards. -/
theorem exists_isUp (h : IsLinkParam V c a) (hst : ∀ k e, HasStraightEnd H.chartFun a k e)
    (j : Fin m) (e : Bool) :
    ∃ (a' : Fin m → ℝ × ℝ → Sbar × ℝ) (h' : IsLinkParam V c a'),
      LinkClass.mk (linkOf h') = LinkClass.mk (linkOf h) ∧
      (∀ k e', endPoint (a' k) e' = endPoint (a k) e') ∧
      (∀ k e', HasStraightEnd H.chartFun a' k e') ∧ (∃ δ, H.IsUp a' j e δ) ∧
      ∀ k e', (∃ δ, H.IsUp a k e' δ) → ∃ δ, H.IsUp a' k e' δ := by
  obtain ⟨δ, ζ, h₀, w, hδ, hse⟩ := hst j e
  have hv := h.endPoint_mem j e
  have hχ : IsEndChart V (H.chartFun (endPoint (a j) e)) (endPoint (a j) e) := by
    rw [H.chartFun_of_mem hv]
    exact H.isEndChart ⟨_, hv⟩
  have hfree : ∀ y ∈ Icc (min (h₀ - w) (h₀ - w)) (max (h₀ + w) (h₀ + w)),
      (endPoint (a j) e, y) ∉ restSet c a j ∧
        ∀ s ∈ Icc (-1 : ℝ) 1, a j (endFlip e (1, s)) ≠ (endPoint (a j) e, y) := by
    intro y hy
    rw [min_self, max_self] at hy
    have hw := hse.2.2.1
    have hs : (y - h₀) / w ∈ Icc (-1 : ℝ) 1 :=
      ⟨by rw [le_div_iff₀ hw]; linarith [hy.1], by rw [div_le_iff₀ hw]; linarith [hy.2]⟩
    have hmem := zero_mk_mem_endRect hse.1.1.le hs
    have he : a j (endFlip e (0, (y - h₀) / w)) = (endPoint (a j) e, y) := by
      have e1 : a j (endFlip e (0, (y - h₀) / w)) = _ := (hse.2.2.2 _ hmem).2
      rw [e1]
      simp [straightFst, straightSnd, mul_div_cancel₀ _ hw.ne',
        show (H.chartFun (endPoint (a j) e)).symm 0 = endPoint (a j) e from
          hχ.map_self ▸ (H.chartFun (endPoint (a j) e)).left_inv hχ.mem_source]
    have hp : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ∀ s ∈ Icc (-1 : ℝ) 1, endFlip e (t, s) ∈ bandRect :=
      fun t ht s hs => mapsTo_endFlip e ⟨ht, hs⟩
    refine ⟨fun hmem' => disjoint_left.1 (h.disjoint_image_restSet j)
      (mem_image_of_mem (a j) (hp 0 (left_mem_Icc.2 zero_le_one) _ hs)) (he ▸ hmem'),
      fun s hs' hne => ?_⟩
    have := congrArg Prod.fst (congrArg (endFlip e) (h.isArcParam j |>.injOn
      (hp 1 (right_mem_Icc.2 zero_le_one) s hs') (hp 0 (left_mem_Icc.2 zero_le_one) _ hs)
      (hne.trans he.symm)))
    rw [endFlip_endFlip, endFlip_endFlip] at this
    exact one_ne_zero this
  obtain ⟨A, h', hmk, hfar, hpt, δ', hδ', -, hA⟩ :=
    exists_turn h j e hχ hse (Complex.log (Complex.I / ζ)) hse.2.2.1 hfree
  have hζ : ζ * Complex.exp (Complex.log (Complex.I / ζ)) = Complex.I := by
    rw [Complex.exp_log (div_ne_zero Complex.I_ne_zero hse.2.1), mul_div_cancel₀ _ hse.2.1]
  rw [hζ] at hA
  have hkeep : ∀ e', e' ≠ e → ∀ p ∈ bandRect, p.1 ≤ 1 / 2 →
      A (endFlip e' p) = a j (endFlip e' p) := fun e' he p hp hp1 =>
    hfar _ (mapsTo_endFlip e' hp) (by
      cases e <;> cases e' <;> simp_all [endFlip] <;> linarith)
  have hpt' : ∀ k e', endPoint (Function.update a j A k) e' = endPoint (a k) e' := by
    intro k e'
    rcases eq_or_ne k j with rfl | hk
    · rw [Function.update_self]
      rcases eq_or_ne e' e with rfl | he
      · exact hpt
      · exact congrArg Prod.fst (hkeep e' he (0, 0) (zero_mk_mem_endRect zero_le_one
          (by norm_num)) (by norm_num))
    · rw [Function.update_of_ne hk]
  have hup : ∃ δ, H.IsUp (Function.update a j A) j e δ :=
    ⟨δ', hδ'.2, h₀, w, by rw [hpt' j e, Function.update_self]; exact hA⟩
  have hother : ∀ k e', ¬(k = j ∧ e' = e) → ∀ δ ζ h₁ w₁, δ ≤ 1 / 2 →
      IsStraightEnd (H.chartFun (endPoint (a k) e')) (a k ∘ endFlip e') δ ζ h₁ w₁ →
      IsStraightEnd (H.chartFun (endPoint (Function.update a j A k) e'))
        (Function.update a j A k ∘ endFlip e') δ ζ h₁ w₁ := by
    intro k e' hne δ₁ ζ₁ h₁ w₁ hδ₁ hs₁
    rw [hpt']
    rcases eq_or_ne k j with rfl | hk
    · rw [Function.update_self]
      refine ⟨hs₁.1, hs₁.2.1, hs₁.2.2.1, fun p hp => ⟨(hs₁.2.2.2 p hp).1, ?_⟩⟩
      exact (hkeep e' (fun e'' => hne ⟨rfl, e''⟩) p ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
        (hp.1.2.trans hδ₁)).trans (hs₁.2.2.2 p hp).2
    · rwa [Function.update_of_ne hk]
  refine ⟨_, h', hmk, hpt', fun k e' => ?_, hup, fun k e' hk => ?_⟩
  · by_cases hke : k = j ∧ e' = e
    · obtain ⟨rfl, rfl⟩ := hke
      obtain ⟨d, hd, h₁, w₁, hd'⟩ := hup
      exact ⟨d, _, h₁, w₁, hd, hd'⟩
    · obtain ⟨δ₁, ζ₁, h₁, w₁, hδ₁, hs₁⟩ := hst k e'
      exact ⟨δ₁, ζ₁, h₁, w₁, hδ₁, hother k e' hke _ _ _ _ hδ₁ hs₁⟩
  · by_cases hke : k = j ∧ e' = e
    · obtain ⟨rfl, rfl⟩ := hke
      exact hup
    · obtain ⟨d, hd, h₁, w₁, hd'⟩ := hk
      exact ⟨d, hd, h₁, w₁, hother k e' hke _ _ _ _ hd hd'⟩

/-- **All ends are turned upwards**, keeping the punctures. -/
theorem exists_forall_isUp (h : IsLinkParam V c a) :
    ∃ (a' : Fin m → ℝ × ℝ → Sbar × ℝ) (h' : IsLinkParam V c a'),
      LinkClass.mk (linkOf h') = LinkClass.mk (linkOf h) ∧
      (∀ k e, endPoint (a' k) e = endPoint (a k) e) ∧ ∀ k e, ∃ δ, H.IsUp a' k e δ := by
  classical
  have hχ : ∀ v ∈ V, IsEndChart V (H.chartFun v) v := fun v hv => by
    rw [H.chartFun_of_mem hv]
    exact H.isEndChart ⟨v, hv⟩
  suffices hT : ∀ T : Finset (Fin m × Bool), ∃ (a' : Fin m → ℝ × ℝ → Sbar × ℝ)
      (h' : IsLinkParam V c a'), LinkClass.mk (linkOf h') = LinkClass.mk (linkOf h) ∧
      (∀ k e, endPoint (a' k) e = endPoint (a k) e) ∧ (∀ k e, HasStraightEnd H.chartFun a' k e) ∧
      ∀ q ∈ T, ∃ δ, H.IsUp a' q.1 q.2 δ by
    obtain ⟨a', h', h1, h2, -, h3⟩ := hT Finset.univ
    exact ⟨a', h', h1, h2, fun k e => h3 (k, e) (Finset.mem_univ _)⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨a', h', h1, h2, h3⟩ := exists_forall_hasStraightEnd h hχ
    exact ⟨a', h', h1, h2, h3, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  | insert q T _ ih =>
    obtain ⟨a', h', h1, h2, h3, h4⟩ := ih
    obtain ⟨a'', h'', g1, g2, g3, g4, g5⟩ := H.exists_isUp h' h3 q.1 q.2
    refine ⟨a'', h'', g1.trans h1, fun k e => (g2 k e).trans (h2 k e), g3, fun r hr => ?_⟩
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact g4
    · exact g5 _ _ (h4 r hr)

end Skein.RogerYang.Holes
