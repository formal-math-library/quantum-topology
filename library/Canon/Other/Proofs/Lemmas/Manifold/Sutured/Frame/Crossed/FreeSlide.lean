import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.BelowLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.ChartExists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.FingerChart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.LowSlide

/-!
# Slides at least frames cross sutures

A slide along a box with no suture to cross removes cross-sections at the same measure. So at a
least frame every slide crosses a suture. As a box can be built along each arc that reaches the
edge, at whatever level it leaves the core, below each of these a suture lies.

## Main results

* `Canon.Sutured.Frame.IsLeast.cuts_nonempty`
* `Canon.Sutured.Frame.IsLeast.rayFoot_sutures_nonempty`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}

/-- **Every slide of a least frame crosses a suture.** -/
theorem IsLeast.cuts_nonempty (h : F.IsLeast φ) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    {i : Fin F.card} {Λ : ℝ} {A : ℂ ≃L[ℝ] ℂ} {M Lv : Finset ℝ} {top r : ℝ} {C : Finset ℝ}
    {g : ℝ × ℝ → ℝ} {a L : ℝ → ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : F.IsSlideBox φ i Λ A M Lv top r C g a L f) : C.Nonempty := by
  by_contra hC
  rw [Finset.not_nonempty_iff_eq_empty] at hC
  subst hC
  obtain ⟨φ₁, F₃, hswap, hmeas, hsec, hlt⟩ := he.exists_swap_fewer hφ hm h.sectioned
  obtain ⟨F₄, hmeas₄, -, hcross, hcount⟩ := F₃.exists_isCrossed hswap.isSheet hsec
  exact h.least φ₁ F₄ hswap (hmeas₄.trans hmeas) hcross (Prod.Lex.left _ _ (hcount.trans_lt hlt))

omit [SigmaCompactSpace N] [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Between two levels a ray stays in one component off the arc. -/
private theorem connectedComponentIn_gap {i : Fin F.card} {M : Finset ℂ} {Lv : Finset ℝ}
    {e : OpenPartialHomeomorph (ℂ × ℝ) N} (he : F.IsFingerChart φ i M Lv e) {T : ℝ} (hT : T ∈ Lv)
    {v : ℂ} (hv : v ∈ M) :
    let D := connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T))
    let A₀ := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e ((2 : ℂ) * v, T))
    ∀ ρ ∈ Icc (1 : ℝ) 4, ∀ ρ' ∈ Icc (1 : ℝ) 4, ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1,
      (∀ l ∈ Lv, l ∉ uIcc x x') →
      connectedComponentIn (D \ A₀) (e ((ρ : ℂ) * v, x)) =
        connectedComponentIn (D \ A₀) (e ((ρ' : ℂ) * v, x')) := by
  intro D A₀ ρ hρ ρ' hρ' x hx x' hx' hn
  obtain ⟨hT0, hT1⟩ : 0 < T ∧ T < 1 / 2 := he.levels hT
  set R : ℝ × ℝ → ℂ × ℝ := fun q => ((q.1 : ℂ) * v, q.2)
  have hR : ∀ q ∈ Icc (1 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1,
      R q ∈ fingerBox ∧ e (R q) ∈ discSet P F.core F.disc := fun q hq => by
    have hn : ‖(q.1 : ℂ) * v‖ = q.1 := by
      simp [he.norm_ray v hv, abs_of_nonneg (zero_le_one.trans hq.1.1)]
    have hb : R q ∈ fingerBox := ⟨hn.trans_le hq.1.2, abs_le.2 ⟨by linarith [hq.2.1], hq.2.2⟩⟩
    refine ⟨hb, (he.disc_iff _ hb hq.2.1).2 ⟨hn.symm ▸ hq.1.1, ?_⟩⟩
    rwa [hn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by linarith [hq.1.1]))]
  have hc : ContinuousOn (e ∘ R) (Icc (1 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1) :=
    e.continuousOn.comp (by fun_prop) fun q hq => he.box_subset (hR q hq).1
  have hD : ∀ q ∈ Icc (1 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1, e (R q) ∈ D := fun q hq =>
    (((convex_Icc _ _).prod (convex_Icc _ _)).isPreconnected.image _ hc).subset_connectedComponentIn
      ⟨(2, T), ⟨⟨by norm_num, by norm_num⟩, hT0.le, by linarith⟩, by simp [R]⟩
      (image_subset_iff.2 fun q hq => (hR q hq).2) (mem_image_of_mem _ hq)
  have hsub : Icc (1 : ℝ) 4 ×ˢ uIcc x x' ⊆ Icc (1 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono subset_rfl (ordConnected_Icc.uIcc_subset hx hx')
  have hoff : e ∘ R '' (Icc (1 : ℝ) 4 ×ˢ uIcc x x') ⊆ D \ A₀ := image_subset_iff.2 fun q hq =>
    ⟨hD q (hsub hq), fun hA => hn _
      ((he.sheet_iff _ (hR q (hsub hq)).1 (hsub hq).2.1).1 (connectedComponentIn_subset _ _ hA).2)
      hq.2⟩
  exact (connectedComponentIn_eq ((((convex_Icc _ _).prod
    (convex_uIcc x x')).isPreconnected.image (e ∘ R) (hc.mono hsub)).subset_connectedComponentIn
      (mem_image_of_mem (e ∘ R) (show (ρ', x') ∈ Icc (1 : ℝ) 4 ×ˢ uIcc x x' from
        ⟨hρ', right_mem_uIcc⟩)) hoff
      (mem_image_of_mem (e ∘ R) (show (ρ, x) ∈ Icc (1 : ℝ) 4 ×ˢ uIcc x x' from
        ⟨hρ, left_mem_uIcc⟩)))).symm

/-- Below an arc that reaches the edge the foot of the ray reaches a suture, which is not reached
from just above the arc: else the slide along the arc would cross none. -/
private theorem IsLeast.exists_suture_below (h : F.IsLeast φ) (hφ : P.IsSheet φ)
    (hmE : P.MeetsEdge φ) {i : Fin F.card} {M : Finset ℂ} {Lv : Finset ℝ}
    {e : OpenPartialHomeomorph (ℂ × ℝ) N} (he : F.IsFingerChart φ i M Lv e) {T : ℝ} (hT : T ∈ Lv)
    {v : ℂ} (hv : v ∈ M)
    (hedge : (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
      (e ((2 : ℂ) * v, T)) ∩ P.edge).Nonempty) :
    let D := connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T))
    let A₀ := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e ((2 : ℂ) * v, T))
    ∃ z ∈ P.sutures, z ∈ connectedComponentIn (D \ A₀) (e (v, 0)) ∧
      ∀ ρ ∈ Icc (1 : ℝ) 4, ∀ x ∈ Ioc T 1, (∀ l ∈ Lv, l ≤ x → l ≤ T) →
        z ∉ connectedComponentIn (D \ A₀) (e ((ρ : ℂ) * v, x)) := by
  intro D A₀
  obtain ⟨Lv', T', c, e', he', hT', hc, hc1, hc2, hgap, htop, hfoot, hpre⟩ :=
    he.exists_belowNext hT
  obtain ⟨a, c₁, η, r, δ, τ, C, f', hsq⟩ := he'.exists_squareTube hφ h.transverse
    h.transverse_edge h.off_sutures hT' hv (by rwa [htop]) isOpen_univ (subset_univ _) hc hc1 hgap
  obtain ⟨Λ, A, M', Lv'', top, r', C', g, a', L, f, m₀, hbox, -, -, -, hcard, -⟩ :=
    hsq.exists_slideBox hφ h.transverse he' hT' hv (by rwa [htop]) (subset_univ _) hc hc1 hc2 hgap
  obtain ⟨Y, hY⟩ := Finset.card_pos.1
    ((Finset.card_pos.2 (h.cuts_nonempty hφ hmE hbox)).trans_le hcard)
  obtain ⟨hu, hz, hs⟩ := hsq.mem_below hY
  simp only [htop, hfoot] at hz
  refine ⟨_, hs, hz, fun ρ hρ x hx hnext hzx => ?_⟩
  obtain ⟨x₁, hx₁, hnext₁, hx₁e⟩ := hpre c ⟨hc, le_rfl⟩
  have hT0 := (he.levels hT).1.le
  rw [connectedComponentIn_gap he hT hv ρ hρ ρ hρ x ⟨hT0.trans hx.1.le, hx.2⟩ x₁
    ⟨hT0.trans hx₁.1.le, hx₁.2⟩ fun l hl hlx => ((lt_inf_iff.2 ⟨hx.1, hx₁.1⟩).trans_le hlx.1).not_ge
      ((le_total x x₁).elim (fun h => hnext₁ l hl (hlx.2.trans (sup_le h le_rfl)))
        fun h => hnext l hl (hlx.2.trans (sup_le le_rfl h)))] at hzx
  have hdisj := hsq.above_disjoint ρ hρ c ⟨hc, le_rfl⟩
  simp only [htop, hx₁e] at hdisj
  exact disjoint_left.1 hdisj hzx hu

/-- Off an arc of a least frame that reaches the edge the foot of its ray reaches a suture. -/
theorem IsLeast.rayFoot_sutures_nonempty (h : F.IsLeast φ) (hφ : P.IsSheet φ)
    (hmE : P.MeetsEdge φ) {i : Fin F.card} {M : Finset ℂ} {Lv : Finset ℝ}
    {e : OpenPartialHomeomorph (ℂ × ℝ) N} (he : F.IsFingerChart φ i M Lv e) {T : ℝ} (hT : T ∈ Lv)
    {v : ℂ} (hv : v ∈ M)
    (hedge : (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
      (e ((2 : ℂ) * v, T)) ∩ P.edge).Nonempty)
    {ρ : ℝ} (hρ : ρ ∈ Icc (1 : ℝ) 4) :
    let D := connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T))
    let A₀ := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e ((2 : ℂ) * v, T))
    (connectedComponentIn (D \ A₀) (e ((ρ : ℂ) * v, 0)) ∩ P.sutures).Nonempty := by
  obtain ⟨z, hs, hz, -⟩ := h.exists_suture_below hφ hmE he hT hv hedge
  refine ⟨z, ?_, hs⟩
  rw [connectedComponentIn_gap he hT hv ρ hρ 1 ⟨le_rfl, by norm_num⟩ 0 (left_mem_Icc.2 zero_le_one)
    0 (left_mem_Icc.2 zero_le_one) fun l hl hl0 => ?_]
  · simpa using hz
  · rw [uIcc_self, mem_singleton_iff] at hl0
    exact (he.levels hl).1.ne' hl0

end Canon.Sutured.Frame

end
