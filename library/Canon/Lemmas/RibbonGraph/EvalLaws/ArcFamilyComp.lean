/-
Moving an arc of a ribbon along a family of curves given in another parameter of the ribbon.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ArcFamily

/-!
# Moving an arc of a ribbon, in another parameter

Let an arc of a ribbon `ρ` of a diagram `E` without coupons be a curve `γ`, framed by `ν`, run
through a change of parameter `w`: `E.strand ρ s = γ (w s)` on a window of the parameters of
`ρ`, where `w` is injective with non-zero derivative (increasing or decreasing). A family of
framed curves that starts at `γ`, `ν` and moves them on a set `J` of their parameters only
moves the arc of `ρ`: if its curves are embedded, framed, in the open cube and clear of the
rest of `E`, the diagram with the arc of `ρ` replaced by the last curve of the family, in the
parameter of `ρ`, exists, and its tangles are fixed-end isotopic to those of `E`.

* `RibbonGraphB.Diagram.exists_fixedEndIsotopic_of_arcFamily_comp`: the isotopy.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- **Moving an arc of a ribbon along a family in another parameter.** Let `E` be a diagram
without coupons between centred boundaries and `ρ` a ribbon of `E` that is not an annulus. Let
`γ`, `ν` be a smooth curve and vector field and `w` a smooth function such that, on a window
`[a, b]` inside `(0, 1)`, the ribbon `ρ` is `γ ∘ w` framed by `ν ∘ w`, with `w` injective with
non-zero derivative. Let `Γ (u, ·)`, `N (u, ·)` be a jointly smooth family that starts at `γ`,
`ν` and agrees with them at all times `u ∈ [0, 1]` outside a set `J` of parameters, where the
parameters `s` of `ρ` with `w s` in the closure of `J` lie in `(a, b)`. Suppose that at every
time the curve `Γ (u, ·)` is injective on `J`, its velocity and `N (u, ·)` are linearly
independent on the closure of `J`, and its points over `J` lie in the open cube and are not
points of `E` other than points of `ρ` at parameters `s` with `w s ∈ J`. Then there is a diagram
with the same graph and colours whose ribbons are those of `E`, except that `ρ` is
`s ↦ E.strand ρ s + (Γ (1, w s) - γ (w s))`, framed likewise; and its tangles are fixed-end
isotopic to the tangles of `E`. -/
theorem exists_fixedEndIsotopic_of_arcFamily_comp (hA : A.IsCentred) (hB : B.IsCentred)
    (E : Diagram A B) (h0 : E.graph.coupons = 0) (ρ : Fin E.graph.ribbons)
    (hρ : E.graph.annular ρ = false) {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hν : ContDiff ℝ ∞ ν) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) {Γ N : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hN : ContDiff ℝ ∞ N) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hstrand : ∀ s ∈ Icc a b, E.strand ρ s = γ (w s) ∧ E.framing ρ s = ν (w s))
    (hw' : ∀ s ∈ Icc a b, deriv w s ≠ 0) (hwinj : InjOn w (Icc a b)) {J : Set ℝ}
    (hJ : ∀ s, w s ∈ closure J → s ∈ Ioo a b)
    (hΓ0 : ∀ v, Γ (0, v) = γ v) (hN0 : ∀ v, N (0, v) = ν v)
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v, v ∉ J → Γ (u, v) = γ v ∧ N (u, v) = ν v)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun v => Γ (u, v)) J)
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ closure J,
      LinearIndependent ℝ ![deriv (fun v => Γ (u, v)) v, N (u, v)])
    (hcube : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ J, Γ (u, v) ∈ openCube)
    (hclear : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ J, ∀ r, ∀ s' ∈ Icc (0 : ℝ) 1,
      E.strand r s' = Γ (u, v) → r = ρ ∧ w s' ∈ J) :
    ∃ E' : Diagram A B, ∃ h : E'.HasStrands E.graph
        (Function.update E.strand ρ fun s => E.strand ρ s + (Γ (1, w s) - γ (w s)))
        (Function.update E.framing ρ fun s => E.framing ρ s + (N (1, w s) - ν (w s))),
      (∀ r, E'.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r) ∧
      ∀ {n k : ℕ} {T T' : FramedTangleB n k}, E.IsTangle T → E'.IsTangle T' →
        T.FixedEndIsotopic T' := by
  have hpair : ContDiff ℝ ∞ fun z : ℝ × ℝ => ((z.1, w z.2) : ℝ × ℝ) :=
    contDiff_fst.prodMk (hw.comp contDiff_snd)
  have hwz : ContDiff ℝ ∞ fun z : ℝ × ℝ => w z.2 := hw.comp contDiff_snd
  -- a parameter of the window is in `[0, 1]`
  have h01 : ∀ s ∈ Icc a b, s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨ha.le.trans hs.1, hs.2.trans hb.le⟩
  -- on the window the curves of the family are the curves `Γ (u, ·)` in the parameter of `ρ`
  have hΓw : ∀ u, ∀ s ∈ Icc a b, E.strand ρ s + (Γ (u, w s) - γ (w s)) = Γ (u, w s) :=
    fun u s hs => by rw [(hstrand s hs).1, add_sub_cancel]
  have hNw : ∀ u, ∀ s ∈ Icc a b, E.framing ρ s + (N (u, w s) - ν (w s)) = N (u, w s) :=
    fun u s hs => by rw [(hstrand s hs).2, add_sub_cancel]
  -- off the moving parameters nothing changes
  have hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, w s ∉ J →
      E.strand ρ s + (Γ (u, w s) - γ (w s)) = E.strand ρ s ∧
        E.framing ρ s + (N (u, w s) - ν (w s)) = E.framing ρ s := fun u hu s hs => by
    rw [(hfix u hu _ hs).1, (hfix u hu _ hs).2, sub_self, sub_self, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  refine E.exists_fixedEndIsotopic_of_arcFamily hA hB h0 ρ hρ
    (Γ := fun z => E.strand ρ z.2 + (Γ (z.1, w z.2) - γ (w z.2)))
    (N := fun z => E.framing ρ z.2 + (N (z.1, w z.2) - ν (w z.2)))
    (((E.strand_contDiff ρ).comp contDiff_snd).add ((hΓ.comp hpair).sub (hγ.comp hwz)))
    (((E.framing_contDiff ρ).comp contDiff_snd).add ((hN.comp hpair).sub (hν.comp hwz)))
    ha hb (fun s => by simp [hΓ0]) (fun s => by simp [hN0])
    (fun u hu s hs => ?_) (fun u hu s hs s' hs' h => ?_) (fun u hu s hs => ?_)
    (fun u hu s hs => ?_) (fun u hu s hs r s' hs' h => ?_)
  · exact hoff u hu s fun hJs => hs (hJ s (subset_closure hJs))
  · -- injectivity
    have hs1 := Ioo_subset_Icc_self hs
    have hs1' := Ioo_subset_Icc_self hs'
    simp only at h
    rw [hΓw u s hs1, hΓw u s' hs1'] at h
    by_cases hJs : w s ∈ J
    · by_cases hJs' : w s' ∈ J
      · exact hwinj hs1 hs1' (hinj u hu hJs hJs' h)
      · rw [(hfix u hu _ hJs').1, ← (hstrand s' hs1').1] at h
        exact absurd (hclear u hu _ hJs ρ s' (h01 s' hs1') h.symm).2 hJs'
    · by_cases hJs' : w s' ∈ J
      · rw [(hfix u hu _ hJs).1, ← (hstrand s hs1).1] at h
        exact absurd (hclear u hu _ hJs' ρ s (h01 s hs1) h).2 hJs
      · rw [(hfix u hu _ hJs).1, (hfix u hu _ hJs').1, ← (hstrand s hs1).1,
          ← (hstrand s' hs1').1] at h
        rcases (E.strand_injective ρ ρ s s' (h01 s hs1) (h01 s' hs1') h).2 with h2 | ⟨h2, -⟩
        · exact h2
        · rw [hρ] at h2
          exact absurd h2 (by simp)
  · -- the framing
    by_cases hcl : w s ∈ closure J
    · have hsI := hJ s hcl
      have hev : (fun s => E.strand ρ s + (Γ (u, w s) - γ (w s))) =ᶠ[𝓝 s]
          fun s => Γ (u, w s) := by
        filter_upwards [Ioo_mem_nhds hsI.1 hsI.2] with t ht using
          hΓw u t (Ioo_subset_Icc_self ht)
      have hΓu : ContDiff ℝ ∞ fun v : ℝ => Γ (u, v) :=
        hΓ.comp (contDiff_const.prodMk contDiff_id)
      have hd : deriv (fun s => E.strand ρ s + (Γ (u, w s) - γ (w s))) s =
          deriv w s • deriv (fun v => Γ (u, v)) (w s) := by
        rw [hev.deriv_eq]
        exact ((hΓu.differentiable (by simp) _).hasDerivAt.scomp s
          (hw.differentiable (by simp) s).hasDerivAt).deriv
      simp only
      rw [hd, hNw u s hs]
      have hL := hind u hu _ hcl
      rw [LinearIndependent.pair_iff] at hL ⊢
      intro x y hxy
      have := hL (x * deriv w s) y (by rw [mul_smul]; exact hxy)
      exact ⟨by simpa [hw' s hs] using this.1, this.2⟩
    · have hopen : ∀ᶠ t in 𝓝 s, w t ∉ closure J :=
        (hw.continuous.continuousAt (x := s)).eventually
          (isClosed_closure.isOpen_compl.mem_nhds hcl)
      have hev : (fun s => E.strand ρ s + (Γ (u, w s) - γ (w s))) =ᶠ[𝓝 s] E.strand ρ := by
        filter_upwards [hopen] with t ht using
          (hoff u hu t fun hJt => ht (subset_closure hJt)).1
      simp only
      rw [hev.deriv_eq, (hoff u hu s fun hJs => hcl (subset_closure hJs)).2]
      exact E.framing_independent ρ s (h01 s hs)
  · -- the cube
    have hs1 := Ioo_subset_Icc_self hs
    simp only
    by_cases hJs : w s ∈ J
    · rw [hΓw u s hs1]
      exact hcube u hu _ hJs
    · rw [(hoff u hu s hJs).1]
      refine E.strand_mem_openCube ρ s (h01 s hs1) fun e _ => ?_
      cases e
      · simp only [level, Bool.false_eq_true, if_false]
        exact (ha.trans hs.1).ne'
      · simp only [level, if_true]
        exact (hs.2.trans hb).ne
  · -- the rest of the diagram
    have hs1 := Ioo_subset_Icc_self hs
    simp only at h
    by_cases hJs : w s ∈ J
    · rw [hΓw u s hs1] at h
      obtain ⟨hr, hJ'⟩ := hclear u hu _ hJs r s' hs' h
      exact ⟨hr, hJ s' (subset_closure hJ')⟩
    · rw [(hoff u hu s hJs).1] at h
      obtain ⟨hr, h2⟩ := E.strand_injective r ρ s' s hs' (h01 s hs1) h
      refine ⟨hr, ?_⟩
      rcases h2 with h2 | ⟨h2, -⟩
      · rw [h2]
        exact hs
      · rw [hr, hρ] at h2
        exact absurd h2 (by simp)

end Diagram

end RibbonGraphB

end
